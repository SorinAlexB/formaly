"""Reads a source file into functions + contracts, and refuses what it cannot model exactly."""
import ast
from dataclasses import dataclass, field

DECORATORS = {"requires", "ensures", "decreases", "loose", "verify"}
SPEC_ONLY = {"old", "implies", "permutation", "pos"}
BUILTINS = {"len", "abs", "min", "max", "sum", "all", "any", "range", "enumerate", "list", "int", "bool"}
RESERVED = BUILTINS | SPEC_ONLY | DECORATORS | {"invariant", "result"}


class Unsupported(Exception):
    def __init__(self, message, node=None):
        super().__init__(message)
        self.message = message
        self.line = getattr(node, "lineno", None)


def pretty(expr):
    """ast.unparse writes all((x for x in xs)); people write all(x for x in xs)."""
    text = ast.unparse(expr)
    for n in ast.walk(expr):
        if isinstance(n, ast.GeneratorExp):
            inner = ast.unparse(n)
            text = text.replace(f"({inner})", inner)
    return text


@dataclass
class Clause:
    expr: ast.expr
    line: int

    @property
    def text(self):
        return pretty(self.expr)


@dataclass
class Loop:
    key: int
    node: ast.stmt
    invariants: list
    decreases: object          # Clause or None
    body: list                 # statements, contract calls removed


@dataclass
class Function:
    name: str
    node: ast.FunctionDef
    line: int
    params: list               # [(name, type)]
    ret: object
    requires: list
    ensures: list
    decreases: object
    loose: object
    body: list
    loops: dict = field(default_factory=dict)     # key -> Loop
    mutates: set = field(default_factory=set)     # list parameters written through
    resizes: set = field(default_factory=set)     # ... whose length may change
    bound: set = field(default_factory=set)       # every local name

    @property
    def types(self):
        return dict(self.params)

    def loop_of(self, node):
        return self.loops[node._loop_key]

    @property
    def functional(self):
        """Same inputs, same scalar output, no side effects: usable as a mathematical function."""
        return not self.mutates and self.ret in ("int", "bool")


@dataclass
class Module:
    functions: dict
    constants: dict
    skipped: list
    rejected: dict             # name -> Unsupported
    path: str = "<source>"

    def callees(self, f, contracts=True, body=True):
        trees = []
        if body:
            trees += f.body
        if contracts:
            trees += contract_exprs(f)
        return {c for t in trees for c in called(t) if c in self.functions or c in self.rejected}


def contract_exprs(f):
    out = [c.expr for c in f.requires + f.ensures]
    if f.decreases:
        out.append(f.decreases.expr)
    for loop in f.loops.values():
        out += [c.expr for c in loop.invariants]
        if loop.decreases:
            out.append(loop.decreases.expr)
    return out


def called(tree):
    return {n.func.id for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}


# ---------------------------------------------------------------- types

def parse_type(node):
    if node is None:
        return None
    if isinstance(node, ast.Constant):
        if node.value is None:
            return "none"
        if isinstance(node.value, str):
            return parse_type(ast.parse(node.value, mode="eval").body)
    if isinstance(node, ast.Name) and node.id in ("int", "bool"):
        return node.id
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        inner = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
        if node.value.id in ("list", "List") and len(inner) == 1 and parse_type(inner[0]) in ("int", "bool"):
            return ("list", parse_type(inner[0]))
        if node.value.id in ("tuple", "Tuple"):
            return ("tuple",) + tuple(parse_type(i) for i in inner)
    raise Unsupported(f"type '{ast.unparse(node)}' is not supported (int, bool, list[int], list[bool], tuple[...])", node)


def show_type(t):
    if t == "none":
        return "None"
    if isinstance(t, tuple):
        return f"{t[0]}[{', '.join(show_type(x) for x in t[1:])}]"
    return str(t)


# ---------------------------------------------------------------- parsing

def clause(call):
    if len(call.args) != 1 or call.keywords or not (
            isinstance(call.args[0], ast.Constant) and isinstance(call.args[0].value, str)):
        raise Unsupported("contracts are written as one string, e.g. requires(\"n >= 0\")", call)
    text = call.args[0].value
    try:
        expr = ast.parse(text.strip(), mode="eval").body
    except SyntaxError as e:
        raise Unsupported(f"cannot parse contract {text!r}: {e.msg}", call)
    for n in ast.walk(expr):
        if hasattr(n, "lineno"):
            n.lineno = n.end_lineno = call.lineno
    return Clause(expr, call.lineno)


def is_call(stmt, name):
    return (isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call)
            and isinstance(stmt.value.func, ast.Name) and stmt.value.func.id == name)


def has_contract(node):
    return any(isinstance(x, ast.Name) and x.id in DECORATORS for d in node.decorator_list for x in ast.walk(d))


def parse_function(node):
    if isinstance(node, ast.AsyncFunctionDef):
        raise Unsupported("async functions are not supported", node)
    req, ens, dec, loose = [], [], None, None
    for d in node.decorator_list:
        name = d.func.id if isinstance(d, ast.Call) and isinstance(d.func, ast.Name) else \
            d.id if isinstance(d, ast.Name) else None
        if name not in DECORATORS:
            raise Unsupported(f"unknown decorator @{ast.unparse(d)} could change what the function does", d)
        if name == "requires":
            req.append(clause(d))
        elif name == "ensures":
            ens.append(clause(d))
        elif name == "decreases":
            dec = clause(d)
        elif name == "loose":
            loose = d.args[0].value if d.args and isinstance(d.args[0], ast.Constant) else "unspecified"
    a = node.args
    if a.vararg or a.kwarg or a.defaults or any(a.kw_defaults) or a.kwonlyargs or a.posonlyargs:
        raise Unsupported("only plain positional parameters without defaults are supported", node)
    params = []
    for p in a.args:
        if p.annotation is None:
            raise Unsupported(f"parameter '{p.arg}' needs a type annotation", p)
        t = parse_type(p.annotation)
        if isinstance(t, tuple) and t[0] == "tuple":
            raise Unsupported("tuple parameters are not supported; pass the parts separately", p)
        params.append((p.arg, t))
    ret = parse_type(node.returns) if node.returns is not None else "none"
    body = [s for i, s in enumerate(node.body)
            if not (i == 0 and isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))]
    f = Function(node.name, node, node.lineno, params, ret, req, ens, dec, loose, body)

    bound = {p for p, _ in params}
    for n in ast.walk(ast.Module(body, [])):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            raise Unsupported("nested functions, classes and lambdas are not supported", n)
        if isinstance(n, (ast.Global, ast.Nonlocal)):
            raise Unsupported("global/nonlocal state is not supported", n)
        if isinstance(n, (ast.NamedExpr, ast.Await, ast.Yield, ast.YieldFrom)):
            raise Unsupported(f"{type(n).__name__} is not supported", n)
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
            bound.add(n.id)
        if isinstance(n, (ast.While, ast.For)):
            n._loop_key = len(f.loops)
            inv, ldec, rest = [], None, list(n.body)
            while rest and (is_call(rest[0], "invariant") or is_call(rest[0], "decreases")):
                c = clause(rest[0].value)
                if is_call(rest[0], "invariant"):
                    inv.append(c)
                else:
                    ldec = c
                rest.pop(0)
            f.loops[n._loop_key] = Loop(n._loop_key, n, inv, ldec, rest or [ast.copy_location(ast.Pass(), n)])
    clash = bound & RESERVED
    if clash:
        raise Unsupported(f"'{sorted(clash)[0]}' shadows a name the contract language needs", node)
    f.bound = bound
    return f


def parse_module(source, path="<source>"):
    tree = ast.parse(source, path)
    functions, constants, skipped, rejected = {}, {}, [], {}
    seen, stores, foreign_star = {}, {}, None
    for n in tree.body:
        for sub in ([n] if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) else ast.walk(n)):
            name = getattr(sub, "name", None) if isinstance(
                sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) else (
                sub.id if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store) else None)
            if name:
                stores[name] = stores.get(name, 0) + 1
            if isinstance(sub, (ast.Import, ast.ImportFrom)):
                ours = isinstance(sub, ast.ImportFrom) and (sub.module or "").split(".")[0] == "formaly"
                for a in sub.names:
                    got = a.asname or a.name.split(".")[0]
                    if a.name == "*" and not ours:
                        foreign_star = sub
                    elif got != a.name and ours or not ours:
                        stores[got] = stores.get(got, 0) + 1
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if not has_contract(n):
                skipped.append(n.name)
                continue
            seen[n.name] = n
        elif isinstance(n, (ast.ClassDef, ast.If, ast.Try, ast.With)):
            for sub in ast.walk(n):
                if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)) and has_contract(sub):
                    name = f"{n.name}.{sub.name}" if isinstance(n, ast.ClassDef) else sub.name
                    rejected[name] = Unsupported("only functions at the top level of a module can be checked", sub)
        elif isinstance(n, (ast.Assign, ast.AnnAssign)) and n.value is not None:
            targets = n.targets if isinstance(n, ast.Assign) else [n.target]
            try:
                value = ast.literal_eval(n.value)
            except ValueError:
                continue
            if type(value) in (int, bool):
                constants.update({t.id: value for t in targets if isinstance(t, ast.Name)})
    # `global X` inside any function could change a "constant"
    changed = {g for n in ast.walk(tree) if isinstance(n, ast.Global) for g in n.names}
    constants = {k: v for k, v in constants.items() if stores.get(k) == 1 and k not in changed}
    for name, node in seen.items():
        try:
            if name in RESERVED:
                raise Unsupported(f"'{name}' shadows a name the contract language needs", node)
            if stores[name] > 1 or name in changed:
                raise Unsupported(f"'{name}' is defined more than once, so it is unclear which one runs", node)
            if RESERVED & set(stores):
                raise Unsupported(f"the module gives '{sorted(RESERVED & set(stores))[0]}' another meaning", node)
            if foreign_star:
                raise Unsupported(f"'{ast.unparse(foreign_star)}' may replace built-in names; import by name", node)
            f = parse_function(node)
            hidden = f.bound & (set(seen) | set(constants))
            if hidden:
                raise Unsupported(f"local name '{sorted(hidden)[0]}' hides a module-level name; rename it", node)
            functions[name] = f
        except Unsupported as e:
            e.line = e.line or node.lineno
            rejected[name] = e
    infer_effects(functions)
    return Module(functions, constants, skipped, rejected, path)


# ---------------------------------------------------------------- what a piece of code may change

def effects(stmts, functions):
    """(names rebound, lists written through, lists whose length may change)"""
    rebound, written, resized = set(), set(), set()
    for n in ast.walk(ast.Module(list(stmts), [])):
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
            rebound.add(n.id)
        elif isinstance(n, ast.Subscript) and isinstance(n.ctx, ast.Store) and isinstance(n.value, ast.Name):
            written.add(n.value.id)
        elif isinstance(n, ast.Call):
            if isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name) \
                    and n.func.attr not in ("copy", "count"):
                written.add(n.func.value.id)
                resized.add(n.func.value.id)
            elif isinstance(n.func, ast.Name) and n.func.id in functions:
                g = functions[n.func.id]
                for (p, _), a in zip(g.params, bind_args(g, n)):
                    if isinstance(a, ast.Name):
                        if p in g.mutates:
                            written.add(a.id)
                        if p in g.resizes:
                            resized.add(a.id)
    return rebound, written, resized


def bind_args(g, call):
    names = [p for p, _ in g.params]
    if any(isinstance(a, ast.Starred) for a in call.args) or any(k.arg is None for k in call.keywords):
        raise Unsupported("* and ** arguments are not supported", call)
    given = dict(zip(names, call.args))
    for k in call.keywords:
        if k.arg not in names or k.arg in given:
            raise Unsupported(f"bad argument '{k.arg}' in call to {g.name}", call)
        given[k.arg] = k.value
    if len(call.args) > len(names) or len(given) != len(names):
        raise Unsupported(f"{g.name} takes {len(names)} arguments", call)
    return [given[n] for n in names]


def infer_effects(functions):
    changed = True
    while changed:
        changed = False
        for f in functions.values():
            lists = {p for p, t in f.params if isinstance(t, tuple)}
            try:
                _, written, resized = effects(f.body, functions)
            except Unsupported:
                continue            # reported properly when the call itself is checked
            if (written & lists, resized & lists) != (f.mutates, f.resizes):
                f.mutates, f.resizes = written & lists, resized & lists
                changed = True
