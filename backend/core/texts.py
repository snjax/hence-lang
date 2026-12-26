"""Strings of bounded length as ordinary words.

A string of at most M bytes becomes its length and ceil(M/32) data words. The
bytes after its end are zero, so equal strings have equal words. This pass
rewrites a specification before the lowering starts: a table of strings turns
into fields of one record, a variable into several, and an equation of strings
into one for each word. Only arguments and results of methods keep their type.
"""
from . import layout
from .ir import IRError


def size(type):
    """Data words of a string type."""
    return (type[1]+31)//32


def unpack(n):
    """The bytes of a string from its number, the inverse of `pack` in Lean."""
    out = []
    while n:
        n, b = divmod(n-1, 256)
        out.append(b)
    return bytes(out[::-1])


def literal(n):
    text = unpack(n)
    return [len(text), *(int.from_bytes(text[i:i+32].ljust(32, b"\0"), "big") for i in range(0, len(text), 32))]


def level(a, b):
    """Two strings with the same number of words."""
    n = max(len(a), len(b))
    return a+[0]*(n-len(a)), b+[0]*(n-len(b))


def is_text(type):
    return isinstance(type, list) and type[0] == "text"


def fields(name, type):
    """The tables that hold a table of strings."""
    return [(f"{name}.length", ["below", type[1]+1])]+[(f"{name}.{i}", "bytes32") for i in range(size(type))]


def elsewhere(steps, spec):
    """Slots of calls, creations, events and errors, where strings are not supported yet."""
    named = {k: {x["name"]: x["inputs"] for x in spec[k]} for k in ("events", "errors")}
    for s in steps:
        match s["op"]:
            case "call":
                yield s, "a call", s["method"]["inputs"]+s["method"]["outputs"]
            case "create":
                yield s, "a creation", s["inputs"]
            case "emit":
                yield s, "an event", named["events"][s["event"]]
            case "require" if s["why"] and s["why"][0] == "error":
                yield s, "an error", named["errors"][s["why"][1]]
            case "branch":
                yield from elsewhere(s["yes"]+s["no"], spec)
            case "inline":
                yield from elsewhere(s["body"], spec)


def rewrite(spec):
    tables = {t["name"]: t["value"] for t in spec["tables"]}
    methods = [m for m in [spec["constructor"], *spec["methods"], spec["receive"]] if m]
    for m in methods:
        for s, where, slots in elsewhere(m["body"], spec):
            if any(is_text(x["type"]) for x in slots):
                raise IRError(f"line {s['line']}: strings in {where} are not supported")
    for name, value in tables.items():
        if is_text(value) and 1+size(value) > layout.WINDOW:
            raise IRError(f"{name} holds texts of up to {value[1]} bytes, and a text in the storage can have at most {32*(layout.WINDOW-1)}")
    if not any(map(is_text, tables.values())) and not any(
            is_text(s["type"]) for m in methods for s in [*m["inputs"], *m["outputs"]]):
        return spec
    out = dict(spec)
    out["tables"] = [x for t in spec["tables"] for x in (
        [t | {"name": n, "value": v} for n, v in fields(t["name"], t["value"])] if is_text(t["value"]) else [t])]
    texts = set()

    def method(m):
        while True:
            try:
                return Scope(tables, texts).method(m)
            except Constant as found:
                texts.add(found.args[0])
    for m in ("constructor", "receive"):
        out[m] = spec[m] and method(spec[m])
    out["methods"] = [method(m) for m in spec["methods"]]
    out["invariants"] = [i | {"rule": Scope(tables, texts).rule(i["rule"])} for i in spec["invariants"]]
    return out


class Constant(Exception):
    """A name for constants turns out to be a string. The specification does not say so where it is bound."""


class Scope:
    """New numbers of the variables: one, or several for a string."""
    def __init__(self, tables, texts, names=(), count=0, origin=(), step=None):
        self.tables, self.names, self.count = tables, list(names), count
        self.texts, self.origin = texts, dict(origin)       # places that bind strings, and the place of each name
        self.step = step        # the step that uses this transition
        self.shape = None       # which results of a transition are strings, once known

    def bind(self, words=None, origin=None):
        """A new variable, or that many words of a string."""
        self.origin[len(self.names)] = origin
        new = list(range(self.count, self.count+(words or 1)))
        self.count += len(new)
        self.names.append(new if words else new[0])

    def method(self, m):
        for s in m["inputs"]:
            for _ in range(s.get("count", 1)):
                self.bind(1+size(s["type"]) if is_text(s["type"]) else None)
        return m | {"body": self.body(m["body"], m["outputs"])}

    def rule(self, r):
        if r[0] == "sum":
            return ["sum", r[1], self.expr(r[2])]
        if r[0] == "adds":
            of = lambda types: Scope(self.tables, self.texts, range(len(types)), len(types))
            return ["adds", r[1], r[2], of(r[1]+r[2]).expr(r[3]), of(r[1]).expr(r[4])]
        if r[0] == "every":
            inner = Scope(self.tables, self.texts, range(len(r[1])), len(r[1]))
            return ["every", r[1], inner.expr(r[2])]
        return [r[0], *map(self.expr, r[1:])]

    def text(self, e):
        """The words of an expression that is certainly a string, or None."""
        if not isinstance(e, list):
            return None
        if e[0] == "var" and isinstance(self.names[e[1]], list):
            return [["var", i] for i in self.names[e[1]]]
        if e[0] == "read" and is_text(self.tables[e[1]]):
            keys = list(map(self.expr, e[2]))
            return [["read", n, keys] for n, _ in fields(e[1], self.tables[e[1]])]
        if e[0] == "ite":
            a, b = self.text(e[2]), self.text(e[3])
            if a or b:
                return self.words(e)
        return None

    def words(self, e):
        """The words of an expression where a string is expected."""
        if isinstance(e, int):
            return literal(e)
        if e[0] == "ite":
            c = self.expr(e[1])
            return [["ite", c, x, y] for x, y in zip(*level(self.words(e[2]), self.words(e[3])))]
        if words := self.text(e):
            return words
        if e[0] == "var" and self.origin.get(e[1]):
            raise Constant(self.origin[e[1]])
        raise IRError("a number is used as a string")

    def value(self, e, origin):
        """The words of a string, or None for a number, in a place that has no type."""
        return self.words(e) if origin in self.texts else self.text(e)

    def expr(self, e):
        if not isinstance(e, list):
            return e
        op, *xs = e
        if op == "var":
            if isinstance(self.names[xs[0]], list):
                raise IRError("a string is used as a number")
            return ["var", self.names[xs[0]]]
        if op == "ctx":
            return e
        if op == "read":
            if is_text(self.tables[xs[0]]):
                raise IRError("a string is used as a number")
            return ["read", xs[0], list(map(self.expr, xs[1]))]
        if op == "eq" and (self.text(xs[0]) or self.text(xs[1])):
            out = 1
            for a, b in list(zip(*level(self.words(xs[0]), self.words(xs[1]))))[::-1]:
                out = ["eq", a, b] if out == 1 else ["ite", ["eq", a, b], out, 0]
            return out
        return [op, *map(self.expr, xs)]

    def body(self, steps, outputs=None):
        """`outputs` are the slots of a method. A transition has none, and its results keep their own shape."""
        out = []
        for k, s in enumerate(steps):
            s, op = dict(s), s["op"]
            where = f"line {s['line']}: " if "line" in s else ""
            each = lambda es: list(map(self.expr, es))
            if op == "bind":
                words = self.value(s["value"], id(steps[k]))
                out += [s | {"value": w} for w in words or [self.expr(s["value"])]]
                self.bind(words and len(words), id(steps[k]))
            elif op == "choose":
                self.bind()
                out.append(s | {"test": self.expr(s["test"])})
            elif op == "require":
                why = s["why"]
                if why and why[0] == "error":
                    why = ["error", why[1], each(why[2])]
                out.append(s | {"test": self.expr(s["test"]), "why": why})
            elif op == "write" and is_text(self.tables[s["table"]]):
                kind, value = s["change"]
                if kind != "set":
                    raise IRError(f"{where}a string can only be replaced as a whole")
                places = fields(s["table"], self.tables[s["table"]])
                words = self.words(value)
                words += [0]*(len(places)-len(words))       # a string that fits has zeros in the words left out
                out += [s | {"table": n, "keys": each(s["keys"]), "change": ["set", w]} for (n, _), w in zip(places, words)]
            elif op == "write":
                kind, value = s["change"]
                out.append(s | {"keys": each(s["keys"]), "change": [kind, value if kind == "solve" else self.expr(value)]})
            elif op == "return":
                values = []
                if outputs is None:
                    given = [self.value(v, (self.step, "result", n)) for n, v in enumerate(s["values"])]
                    shape = [t and len(t) for t in given]
                    if self.shape not in (None, shape):
                        raise IRError(f"{where}a transition returns strings of several sizes")
                    self.shape = shape
                    for v, t in zip(s["values"], given):
                        values += t or [self.expr(v)]
                else:
                    slots = [x["type"] for x in outputs for _ in range(x.get("count", 1))]
                    for t, v in zip(slots, s["values"]):
                        # The length is checked at the end. If it fits, the words left out are zero.
                        values += level(self.words(v), [0]*(1+size(t)))[0][:1+size(t)] if is_text(t) else [self.expr(v)]
                out.append(s | {"values": values})
            elif op == "branch":
                arms = {}
                for side in ("yes", "no"):
                    arm = Scope(self.tables, self.texts, self.names, self.count, self.origin, self.step)
                    arm.shape = self.shape
                    arms[side] = arm.body(s[side], outputs)
                    self.shape = arm.shape
                out.append(s | {"test": self.expr(s["test"])} | arms)
            elif op == "inline":
                args, inner = [], Scope(self.tables, self.texts, step=id(steps[k]))
                for n, a in enumerate(s["args"]):
                    words = self.value(a, (id(steps[k]), n))
                    args += words or [self.expr(a)]
                    inner.bind(words and len(words), (id(steps[k]), n))
                body = inner.body(s["body"])
                for n, size_ in enumerate(inner.shape or []):
                    self.bind(size_, (id(steps[k]), "result", n))
                out.append(s | {"args": args, "body": body})
            else:       # call, send and create take and give numbers
                s |= {k: self.expr(s[k]) for k in ("target", "value") if k in s}
                if "args" in s:
                    s["args"] = each(s["args"])
                for x in s["method"]["outputs"] if op == "call" else [None] if op == "create" else []:
                    for _ in range(x.get("count", 1) if x else 1):
                        self.bind()
                out.append(s)
        return out
