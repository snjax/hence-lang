"""Read the supported subset of the Lean AST. No code generation."""
from dataclasses import dataclass


def node(item):
    if not isinstance(item, dict) or len(item) != 1:
        raise ValueError(f"unsupported AST {item!r}")
    return next(iter(item.items()))


def expr(item):
    kind, d = node(item)
    if kind in ("lit", "scalar", "arg"):
        n = d[{"lit": "n", "scalar": "name", "arg": "index"}[kind]]
        return kind, n
    if kind in ("add", "sub", "mul", "div", "le", "lt", "eq", "ne"):
        return kind, expr(d["x"]), expr(d["y"])
    raise ValueError(f"unsupported expression {kind}")


def rules(body):
    for rule in body:
        if rule["guards"]:
            raise ValueError("conditional clauses not supported")
        op, d = node(rule["clause"])
        if op == "write":
            kind, name = expr(d["target"])
            if kind != "scalar":
                raise ValueError("expected scalar target")
            if d["effect"] == "unknown":
                yield "unknown", name, None
                continue
            effect, v = node(d["effect"])
            yield effect, name, expr(v["value"])
        elif op == "require" and d["reason"] is None:
            yield op, None, expr(d["condition"])
        elif op == "check":
            yield op, None, expr(d["expression"])
        else:
            raise ValueError(f"unsupported clause {op}")


def initial(d):
    values = {}
    for op, name, x in rules(d["creation"]):
        if op != "assign" or x[0] != "lit" or name in values:
            raise ValueError("expected one literal per initializer")
        values[name] = x[1]
    return list(values.items())


@dataclass
class Image:
    runtime: bytes
    slots: dict
    mode: object
    entries: list
    starts: list

    @property
    def reject(self):
        return 5 + 11*len(self.entries) if self.mode == "linear" else 48


def body_offset(mode, tag, method):
    if mode == "linear" and tag % 256 == 0:
        return 12
    return 11 if method["inputs"] else 6
