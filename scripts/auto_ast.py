"""Read the supported subset of the Lean AST. No code generation."""
from dataclasses import dataclass, field


def node(item):
    if not isinstance(item, dict) or len(item) != 1:
        raise ValueError(f"unsupported AST {item!r}")
    return next(iter(item.items()))


def expr(item):
    if item == "sender":
        return "sender", None
    kind, d = node(item)
    if kind == "relation":
        x, y = expr(d["left"]), expr(d["right"])
        if any(arg[0] not in ("arg", "sender", "addr") for arg in (x, y)):
            raise ValueError("expected msg.sender, an address input or a literal for each relation key")
        return "scalar", ("relation", d["name"], x, y)
    if kind == "field":
        owner = expr(d["owner"])
        if owner[0] not in ("sender", "arg"):
            raise ValueError("expected msg.sender or an address input for the field owner")
        # Keep the symbolic owner in the identity of the word. This is
        # never a source identifier, and a different owner may alias it.
        return "scalar", ("field", d["name"], owner)
    if kind == "addr":
        return kind, d["n"]
    if kind == "boolean":
        return kind, d["b"]
    if kind in ("lit", "scalar", "arg"):
        n = d[{"lit": "n", "scalar": "name", "arg": "index"}[kind]]
        return kind, n
    if kind in ("add", "sub", "mul", "div", "le", "lt", "eq", "ne"):
        return kind, expr(d["x"]), expr(d["y"])
    raise ValueError(f"unsupported expression {kind}")


def nat_step(op, x, y, *, guarded=False):
    """Fold exact Nat identities. Discard a partial operand only after checking it."""
    zero, one = ("lit", 0), ("lit", 1)
    if (op in ("add", "sub") and y == zero) or (op in ("mul", "div") and y == one):
        return x
    if (op == "add" and x == zero) or (op == "mul" and x == one):
        return y
    if op == "mul" and zero in (x, y):
        if guarded or not any(obligations(y if x == zero else x)):
            return zero
    if op == "sub" and x == y and (guarded or not any(obligations(x))):
        return zero
    if guarded and op == "div" and x == zero:
        return zero
    if x[0] == y[0] == "lit":
        a, b = x[1], y[1]
        if op == "sub" and b <= a:
            return "lit", a - b
        if op == "div" and b:
            return "lit", a // b
        if op == "mul":
            return "lit", a * b
        if op == "add":
            return "lit", a + b
    return op, x, y


def fold_nat(t, *, guarded=False):
    """Set guarded only where obligations on the original tree are retained."""
    if len(t) != 3:
        return t
    x, y = (fold_nat(child, guarded=guarded) for child in t[1:])
    return nat_step(t[0], x, y, guarded=guarded)


def invariant_terms(spec):
    return [fold_nat(expr(i["holds"]["predicate"])) for i in spec["invariants"] if "holds" in i]


@dataclass(frozen=True)
class Notice:
    name: str
    inputs: tuple
    args: tuple

    @classmethod
    def read(cls, obj):
        return cls(obj["name"], tuple(obj["inputs"]), tuple(map(expr, obj["args"])))


def unconditional(body):
    """Remove prefixes only for structural traversals that visit every clause."""
    return [dict(r, guards=[]) for r in body]


def opposite(test):
    op, x, y = test
    if op in ("eq", "ne"):
        return ("ne" if op == "eq" else "eq", x, y)
    return ("lt" if op == "le" else "le", y, x)


@dataclass(frozen=True)
class Split:
    test: tuple
    off: object
    on: object


def delta_aliases(body, known):
    """Split unresolved field owners; map equal delta targets to one key.

    The branch predicates are total address comparisons. A require fixes
    ownership only on the path reaching the writes, so leave that require
    in place. Preserve all source rules, including debit checks, for replay.
    Multiple assignments to a shared key need a separate feasibility proof.
    """
    groups, facts = {}, {test for test, yes in known.items() if yes}
    for op, key, term in rules(body):
        if op == "require":
            facts.add(term)
        elif isinstance(key, tuple):
            groups.setdefault(key[1], []).append((op, key))

    aliases = {}
    for changes in groups.values():
        if (not all(op in ("credit", "debit", "unknown") for op, _ in changes)
                or sum(op == "unknown" for op, _ in changes) > 1):
            continue
        # Prefer debit keys so an explicit solvency check stays available
        # even when an equal credit is written first in the source.
        representatives = []
        for _, key in sorted(changes, key=lambda change: change[0] != "debit"):
            if key in aliases or key in representatives:
                continue
            for base in representatives:
                x, y = base[2], key[2]
                if ("ne", x, y) in facts or ("ne", y, x) in facts:
                    continue
                if ("eq", x, y) not in facts and ("eq", y, x) not in facts:
                    return ("eq", x, y), {}
                aliases[key] = base
                break
            else:
                representatives.append(key)
    return None, aliases


def paths(method, leaf, *, limit=128):
    """Finite case split of entry predicates, preserving clause order.

    Prefixes are read at entry, never against a partially updated store.
    Only total comparisons can move ahead of an earlier failing clause.
    A split also fixes later occurrences under other prefixes. Bound
    expansion *during* traversal so independent tests cannot exhaust RAM.
    """
    def visit(body, known):
        nonlocal limit
        test, active = None, []
        for r in body:
            for g in r["guards"]:
                t = fold_nat(expr(g))
                if t not in known:
                    if test is None:
                        test = t
                    active.append(r)
                    break
                if not known[t]:
                    break
            else:
                active.append(r)
        if test is None:
            body = unconditional(active)
            test, aliases = delta_aliases(body, known)
        if test is None:
            limit -= 1
            if limit < 0:
                raise ValueError("too many independent conditional paths")
            # Every passing test and the opposite of each failed one hold
            # on this edge. Keep the source clauses intact for the proof.
            arm = dict(method, body=body)
            if aliases:
                arm["aliases"] = aliases
            if known:
                arm["path_conditions"] = tuple(t for t, holds in known.items() if holds)
            return leaf(arm)
        if test[0] not in ("eq", "ne", "lt", "le") or any(obligations(test)):
            raise ValueError("expected a total comparison as branch condition")
        def recurse(value):
            return visit(active, {**known, test: value, opposite(test): not value})
        return Split(test, recurse(False), recurse(True))

    return visit(method["body"], {})


def rules(body):
    for rule in body:
        if rule["guards"]:
            raise ValueError("expected a single path without unresolved conditions")
        op, d = node(rule["clause"])
        if op == "write":
            kind, name = expr(d["target"])
            if kind != "scalar":
                raise ValueError("expected scalar target")
            if d["effect"] == "unknown":
                yield "unknown", name, None
                continue
            effect, v = node(d["effect"])
            if effect == "constrain":
                yield effect, name, (tuple(map(expr, v["captures"])), expr(v["predicate"]))
            else:
                yield effect, name, expr(v["value"])
        elif op == "require":
            why = None if d["reason"] is None else Notice.read(d["reason"])
            yield op, why, expr(d["condition"])
        elif op == "emit":
            yield op, Notice.read(d["event"]), None
        elif op == "check":
            yield op, None, expr(d["expression"])
        else:
            raise ValueError(f"unsupported clause {op}")


def obligations(tree):
    """Definedness of a DSL expression, in dependency order."""
    if len(tree) == 3:
        op, x, y = tree
        yield from obligations(x)
        yield from obligations(y)
        if op == "sub":
            yield "le", y, x
        elif op == "div":
            yield "ne", y, ("lit", 0)


def preconditions(items):
    """Collect guards up to the first effect. First failure fixes the payload."""
    tests = {}
    active = False
    for op, key, x in items:
        if op == "require" and active:
            raise ValueError("put preconditions before writes and events")
        if op not in ("require", "check"):
            active = True
        if active:
            continue
        for test in obligations(x):
            tests.setdefault(test, (False, None))
        if op == "require":
            tests.setdefault(x, (True, key))
    return tests


def constructor_rules(body):
    for op, name, t in rules(body):
        if op in ("assign", "credit", "check"):
            t = fold_nat(t)
            # let bindings and uint256 result bounds may be closed checks.
            # A partial subtraction or division never reduces to a literal.
            if op == "check" and t[0] == "lit":
                continue
        yield op, name, t


def initial(d):
    values = {}
    for op, name, x in constructor_rules(d["creation"]):
        # A let binding of Entity(msg.sender) records this total check.
        if op == "check" and x == ("sender", None):
            continue
        if op != "assign" or x[0] not in ("lit", "addr", "sender") or name in values:
            raise ValueError("expected one literal or msg.sender per initializer")
        if isinstance(name, tuple):
            _, field, owner = name
            if (owner != ("sender", None) or field not in d["fields"]
                    or x[0] != "lit" or not 0 <= x[1] < 1 << 256):
                raise ValueError("expected a uint256 literal for the creator's field")
        values[name] = x[1]
    return list(values.items())


def initial_plan(contract, slots, packing=(), banks=None):
    # Deployment and runtime must use the same tags after a layout is pinned.
    if banks is None:
        banks = contract.get("fields", ())
    pairs = initial(contract)
    if packing:
        if __package__:
            from .auto_pack import physical
        else:
            from auto_pack import physical
        pairs = physical(pairs, packing)
    return dict(slots=list(slots), callers=[k for k, n in pairs if n is None],
                initial=[(k, n) for k, n in pairs if isinstance(k, str) and n is not None],
                endowed=[(1 + banks.index(k[1]), n)
                         for k, n in pairs if isinstance(k, tuple) and n])


@dataclass
class Image:
    runtime: bytes
    slots: dict
    mode: object
    entries: list
    starts: list
    derived: dict = field(default_factory=dict)
    packing: tuple = ()
    banks: tuple = ()
    totals: tuple = ()
    fees: tuple = ()
    wide: dict = field(default_factory=dict)

    @property
    def terminal(self):
        # The last comparison falls through. All jump targets follow it.
        return self.entries.index(min(self.entries))

    @property
    def mask(self):
        return self.mode == "fused" and self.runtime[:1] == b"\x5f"

    @property
    def precheck(self):
        return self.mode == "grouped" and self.runtime[:1] == b"\x60" and self.runtime[2:3] == b"\x36"

    @property
    def preload(self):
        at = 9 if self.precheck else 0
        if self.mode == "grouped" and self.runtime[at:at+1] == b"\x60" and len(self.runtime) >= at+3:
            return self.runtime[at:at+(5 if self.runtime[at+2] == 0x60 else 3)]
        return b""

    @property
    def filter_value(self):
        return self.mode == "grouped" and self.runtime.startswith(bytes.fromhex("5f3560e01c34"))

    @property
    def uniform(self):
        return self.mode == "grouped" and not self.filter_value and (self.runtime[:1] == b"\x5f" or bool(self.preload))

    @property
    def reject(self):
        if self.mask or self.filter_value or self.uniform or self.mode == "local":
            # Terminal PUSH1 destination JUMPI immediately precedes the handler.
            pc = self.entries[self.terminal]
            if not 3 <= pc < len(self.runtime):
                raise ValueError("invalid fused terminal offset")
            return self.runtime[pc-2]
        if self.mode in ("compact", "fused", "grouped"):
            return self.runtime[2]
        return 5 + 11*len(self.entries) if self.mode == "linear" else 48


def body_offset(mode, tag, method, *, last=False):
    if mode == "grouped" or (mode in ("fused", "local") and last):
        return 0
    if mode == "local":
        return 9
    if mode in ("compact", "fused"):
        return 7 if method["inputs"] else 0
    if tag % 256 == 0:
        return 12
    return 11 if method["inputs"] else 6


def formula(tree, slots, fuel=64):
    """Only scalar reads, literals and Nat arithmetic can define the decoder."""
    if not fuel or type(tree) not in (tuple, list):
        raise ValueError("invalid layout expression")
    match tree:
        case ["lit", int(n)] if type(n) is int and 0 <= n < 2**256:
            return "lit", n
        case ["scalar", str(s)] if s in slots:
            return "scalar", s
        case ["div", x, ["lit", int(n)]] if type(n) is int and 1 < n < 2**256:
            return "div", formula(x, slots, fuel-1), ("lit", n)
        case ["div", ["scalar", _] as x, ["scalar" | "add", *_] as y]:
            n, d = formula(x, slots, fuel-1), formula(y, slots, fuel-1)
            if d[0] == "scalar" or ({u[0] for u in d[1:]} == {"lit", "scalar"} and ("lit", 0) not in d):
                return "div", n, d
        case ["add" | "sub" | "mul" as op, x, y]:
            return op, formula(x, slots, fuel-1), formula(y, slots, fuel-1)
    raise ValueError("invalid layout expression")
