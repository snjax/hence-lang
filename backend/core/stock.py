"""Stock lowering: a parsed specification (hence-core-spec/1) becomes IR.

Expressions read the state at entry, so every update waits in a list until the
end of the method, or until a branch where writing early cannot be observed.
Every guard comes from a rule of the specification: a failed requirement, an
operation without a value, an uncovered debit, a value outside its type, a
choice without a solution, or a rejected call.
"""
from dataclasses import dataclass, field, replace
from functools import partial, reduce
import json

from . import computed, excess, ir, kept, share, texts
from .evm import MAX, WORD
from .ir import IRError, Node
from .meet import needs_note
from .nat import (ONE, ZERO, Path, Term, add, compare, div, ite, lit, mod, mul, negate, power, rebuild,
                  sub, subterms, term, value, word)


def bound_of(type):
    """The largest value of a type, or None."""
    if isinstance(type, list):
        head, n = type
        if head == "text":
            raise IRError("strings are supported in state, arguments and results of methods only")
        return (1 << n)-1 if head == "word" else n-1
    return {"uint": None, "address": (1 << 160)-1, "bool": 1, "bytes32": MAX}[type]


PAIR = "(uint256,uint256)"      # one number of two words, the high one first


def wire_of(abi):
    """The largest natural number an ABI value carries."""
    if abi == PAIR:
        return (1 << 512)-1
    if abi == "string":
        raise IRError(f"ABI type {abi} is not supported by the stock lowering")
    bits = ir.scalar_bits(abi)
    return (1 << (bits-1 if abi.startswith("int") else bits))-1


def behind(abi):
    """The number of bits behind the bytes of a `bytes4`, which stand at the left end of their word."""
    return 256-ir.scalar_bits(abi) if abi.startswith("bytes") else 0


def flat(slots):
    """One (abi, bound) per value."""
    out = []
    for s in slots:
        b = bound_of(s["type"])
        abi = s["abi"].split("[")[0]
        w = wire_of(abi)
        out += [(abi, w if b is None else min(b, w), s.get("optional", False))]*s.get("count", 1)
    return out


def wires(p, values, slots):
    """The words of ABI values."""
    out = []
    for v, (abi, _, _) in zip(values, flat(slots)):
        out += p.words(v, 2)[::-1] if abi == PAIR else [p.op("shl", behind(abi), p.one(v)) if behind(abi) else p.one(v)]
    return out


def abi_type(s):
    return s["abi"] + (f"[{s['count']}]" if "count" in s and "[" not in s["abi"] else "")


@dataclass
class Update:
    table: str
    keys: tuple
    kind: str               # set, add, sub, solve
    amount: object = None   # a term, or the choice of an unknown
    cond: object = None
    line: int = field(default=0, compare=False)


def raised(us):
    return next((u.line for u in reversed(us) if u.kind != "sub"), 0)


@dataclass
class State:
    env: list
    updates: list = field(default_factory=list)
    base: int = 0           # version of the state that expressions read
    lock: int = 0
    credited: frozenset = frozenset()   # tables whose credits were already written
    logs: list = field(default_factory=list)    # events that wait for the last check
    around: tuple = ()      # inside of a transition, the values that the lines around it know

    def copy(self, **changes):
        return replace(self, env=list(self.env), updates=list(self.updates), logs=list(self.logs), **changes)


@dataclass
class Later:
    """What the rest of a method may still do."""
    reads: frozenset = frozenset()
    writes: frozenset = frozenset()     # (table, kind)
    typed: bool = False                 # a failure with a reason
    window: bool = False                # a call that lets others in
    calls: bool = False
    returns: bool = False
    emits: bool = False
    ambient: frozenset = frozenset()

    def __or__(self, o):
        return Later(*(getattr(self, f) | getattr(o, f) for f in self.__dataclass_fields__))


def reads(e, out, ambient):
    if isinstance(e, list) and e:
        if e[0] == "read":
            out.add(e[1])
        if e[0] == "ctx":
            ambient.add(e[1])
        for x in e[1:]:
            if isinstance(x, list):
                reads(x if x and isinstance(x[0], str) else ["", *x], out, ambient)


def scan(steps):
    seen, ambient, out = set(), set(), Later()
    for s in steps:
        op = s["op"]
        if op == "restore":
            continue
        for key in ("value", "test", "target"):
            reads(s.get(key), seen, ambient)
        for key in ("keys", "args", "values"):
            reads(["", *s.get(key, [])], seen, ambient)
        if op == "require" and s["why"]:
            out.typed = True
            reads(["", *(s["why"][2] if s["why"][0] == "error" else [])], seen, ambient)
        if op == "write":
            out.writes |= {(s["table"], s["change"][0])}
            reads(["", *s["change"][1:]], seen, ambient)
        if op in ("call", "send", "create"):
            out.calls = True
            out.window |= bool(s.get("during"))
        if op == "return":
            out.returns = True
        if op == "emit":
            out.emits = True
        inner = Later()
        for key in ("yes", "no", "body"):
            if key in s:
                inner = inner | scan(s[key])
        if op == "inline":
            inner.returns = False
        out = out | inner
    out.reads |= frozenset(seen)
    out.ambient |= frozenset(ambient)
    return out


def rename(nodes, env):
    """Replace free names. Inner definitions are unique already."""
    return [replace(n, args=tuple(env.get(a, a) for a in n.args), blocks=tuple(rename(b, env) for b in n.blocks),
                    attrs=n.attrs | {"scope": scoped(n.attrs, env)} if n.op == "loop" else n.attrs)
            for n in nodes]


def scoped(attrs, env):
    """What the names in the annotations of a loop are called after a renaming."""
    return env | {k: env.get(v, v) for k, v in attrs.get("scope", {}).items()}


def ends(nodes):
    """Whether no way through these nodes goes on: they fail, or every arm of their last choice does."""
    return bool(nodes) and (nodes[-1].op == "revert" or nodes[-1].op == "if" and all(map(ends, nodes[-1].blocks)))


def defined(nodes):
    """All names that a list of nodes defines."""
    return {x for n in nodes for x in n.out} | {x for n in nodes for b in n.blocks for x in defined(b)}


def variables(e):
    if not isinstance(e, list):
        return set()
    if e and e[0] == "var":
        return {e[1]}
    return {v for x in e for v in variables(x)}


def ceiling(steps, v):
    """An expression U such that the method fails with empty data unless variable v <= U.

    It comes from a difference U - v that is certainly evaluated before any
    failure with a reason and before any call.
    """
    def find(e):
        if not isinstance(e, list) or not e:
            return None
        if e[0] == "sub" and e[2] == ["var", v] and all(u < v for u in variables(e[1])):
            return e[1]
        for x in e[1:2] if e[0] == "ite" else [k for k in e[2]] if e[0] == "read" else e[1:]:
            u = find(x)
            if u is not None:
                return u
        return None
    for s in steps:
        for e in (s.get("value"), s.get("test") if s["op"] != "choose" else None, s.get("target"), *s.get("keys", []),
                  *s.get("args", []), *s.get("values", []), *s.get("change", [])[1:]):
            u = find(e)
            if u is not None:
                return u
        if s["op"] not in ("bind", "choose", "require", "write", "emit") or s["op"] == "require" and s["why"]:
            return None
    return None


def suggestion(steps, v):
    """An expression U that variable v probably does not exceed: the method asks for v < U or for U - v."""
    def find(e):
        if not isinstance(e, list) or not e:
            return None
        u = e[2] if e[0] in ("lt", "le") and e[1] == ["var", v] else e[1] if (
            e[0] == "sub" and e[2] == ["var", v]) else None
        if u is not None and variables(u) and all(x < v for x in variables(u)):
            return u
        return next((u for x in e[1:] if (u := find(x)) is not None), None)
    for s in steps:
        for e in (s.get("value"), s.get("test"), *s.get("args", []), *s.get("values", []), *s.get("change", [])[1:]):
            u = find(e)
            if u is not None:
                return u
        if s["op"] == "restore":
            return None
    return None


@dataclass
class Site:
    """An inlined transition in one context, over all places that use it."""
    count: int = 0
    size: int = 0
    bounds: list = None     # (least, greatest) of each argument


def nodes(body):
    return sum(1+sum(nodes(b) for b in n.blocks) for n in body)


def owes(body, functions):
    """Whether something in this code has to be proved on the way: a loop or a statement that a join needs."""
    return any(n.op == "loop" or n.op == "note" and n.attrs.get("needed") or any(owes(b, functions) for b in n.blocks)
               or n.op == "invoke" and owes(functions[n.attrs["function"]].body, functions) for n in body)


SHARE = 40      # IR nodes that make a function worth its calls
GROWS = "the new value of {} has to fit one word of the storage"


class Result:
    """How a region ended: with values, or by falling off its end."""
    def __init__(self, values=None):
        self.values = values


class Stock:
    def __init__(self, spec, plan=None, probe=False, gone=None, clock=None, estimates=True, limbs=frozenset()):
        if spec.get("format") != "hence-core-spec/1":
            raise IRError("expected hence-core-spec/1")
        if spec.get("decoding"):
            raise IRError("`decodes` describes code that exists already. The compiler always checks the length and the types of calldata")
        self.spec = spec
        self.tables = {t["name"]: t for t in spec["tables"]}
        self.homes = self.families(spec["tables"])
        self.gone = gone or {}      # fields without a slot, see computed.py
        self.widest = {"sender": (1 << 160)-1, "self": (1 << 160)-1, "time": MAX if clock is None else (1 << clock)-1}
        self.errors = {e["name"]: e for e in spec["errors"]}
        self.events = {e["name"]: e for e in spec["events"]}
        self.count, self.versions = 0, 0
        self.notes = []             # what a certificate still has to prove
        self.duties = []            # invariants that a method with an unknown must keep, see kept.py
        self.large, self.probe = [], probe      # values that may need more than a word. A probe logs them
        self.solvers, self.functions, self.asked = {}, {}, {}
        self.estimates, self.estimated = estimates, False
        self.guess = lambda: None   # a likely start for the solver of the current choice
        # A first pass counts what occurs several times and with which operands.
        self.uses, self.once = {}, None
        if plan:
            from .solve import merge_shapes
            merged, count = merge_shapes(plan.uses), {}
            for k, n in plan.uses.items():
                count[merged[k]] = count.get(merged[k], 0)+n
            self.once = merged, count
        self.sites, self.plan = {}, plan and plan.sites
        self.transitions = {}
        self.first = False
        methods = [m for m in [*spec["methods"], spec["receive"]] if m]
        whole = Later()
        for m in methods:
            whole = whole | self.scan(m["body"])
        self.locked = whole.calls
        self.limbs = limbs
        self.high_bits = {}
        self.immutable = self.tables.keys() - {f for f, _ in whole.writes}
        self.double = set()
        self.assignments = {f for f, k in whole.writes if k == "set"} - {f for f, k in whole.writes if k != "set"}
        windows = []

        def walk(steps):
            for s in steps:
                if s.get("during"):
                    w = tuple(s["during"])
                    if w not in windows:
                        windows.append(w)
                for key in ("yes", "no", "body"):
                    walk(s.get(key, []))
        for m in methods:
            walk(m["body"])
        self.windows = {w: i+2 for i, w in enumerate(windows)}

    def sources(self, table):
        """The tables whose slots a read of this table loads."""
        return set(computed.tables_of(list(self.gone[table]))) if table in self.gone else {table}

    def scan(self, steps):
        later = scan(steps)
        later.reads |= {s for t in later.reads if t in self.gone for s in self.sources(t)}
        return later

    def fresh(self, base="v"):
        self.count += 1
        return f"{base}{self.count}"

    def function(self, base, params, results, body):
        """Declare a function that is compiled once if it is used more than once."""
        name = f"{base}{len(self.functions)+1}"
        env = {x: f"{x}'{name}" for x in params}
        self.functions[name] = ir.Function(name, tuple(env.values()), results, rename(body, env), shared=True)
        return name

    def version(self):
        self.versions += 1
        return self.versions

    def named(self):
        return f"the {self.where}" if self.first else f"{self.where}()"

    def note(self, p, text):
        entry = f"{self.where}, line {p.line}: {text}"
        if entry not in self.notes:
            self.notes.append(entry)

    # Tables
    def table_bound(self, name):
        if name in self.limbs:
            return (1 << 512)-1
        b = bound_of(self.tables[name]["value"])
        return MAX if b is None else b

    def place(self, table):
        return {"family": self.homes[table], "field": table}

    @staticmethod
    def families(tables):
        """The family of every table. The fields of a record that have the same keys are one family. A list in a record has
        one key more than a value beside it, so it cannot be among the fields at the entry of the record."""
        homes, names = {}, {}
        for t in tables:
            home = t["group"], tuple(map(Stock.key_type, t["keys"]))
            homes[t["name"]] = names.setdefault(home, t["name"] if any(g == t["group"] for g, _ in names) else t["group"])
        return homes

    def load(self, p, t, count):
        table, keys, version = t.args
        if table in self.gone:
            plus, minus = ([p.one(x) for x in xs] for xs in self.sums(p, table, version))
            plus, minus = (reduce(lambda a, b: p.op("add", a, b), xs or [0]) for xs in (plus, minus))
            return [p.op("sub", plus, minus) if minus else plus]
        ks = tuple(p.one(k) for k in keys)
        fields = (table+".lo", table+".hi")[:count] if table in self.limbs else (table,)
        vs = [self.fresh() for _ in fields]
        for field, v in zip(fields, vs):
            p.out.append(Node("sload", (v,), ks, self.place(field), line=p.line))
        return vs

    def sums(self, p, table, version):
        """The terms whose sum is a computed field, and those that are taken off."""
        if computed.summed(self.gone[table]):
            raise computed.Needed(table, p.line, where=self.named())
        state = State([], base=version)
        return [[p.simplify(self.expr(p, state, e)[0]) for e in xs] for xs in self.gone[table]]

    def store(self, p, table, keys, amount):
        if table in self.limbs:
            # The constructor can assign different values on different paths.
            # A bound above 512 bits still has to pass the usual range check.
            bits = min(256, (p.hi(amount) >> 256).bit_length())
            self.high_bits[table] = max(self.high_bits.get(table, 1), bits)
            for suffix, v in zip((".lo", ".hi"), p.words(amount, 2)):
                p.out.append(Node("sstore", (), (v,), self.place(table+suffix), line=p.line))
            return
        p.out.append(Node("sstore", (), (*(p.one(k) for k in keys), p.one(amount)), self.place(table), line=p.line))

    def ambient(self, p, name):
        op = {"sender": "caller", "self": "self", "value": "callvalue", "balance": "selfbalance", "time": "timestamp"}[name]
        v = self.fresh()
        p.out.append(Node(op, (v,), line=p.line))
        return v

    def exponential(self, p, base, exponent, k):
        """Repeated multiplication. The exponent is small whenever the result fits."""
        from .solve import spelled
        if k == 1 and value(base) == 2:
            return [p.op("shl", p.one(exponent), 1)]
        names = [self.fresh() for _ in range(k)]
        left = self.fresh()
        q = Path(self, p)
        x = word(names, (1 << 256*k)-1)
        nxt = q.words(mul(x, base), k)
        q.emit("continue", *nxt, q.op("sub", left, 1))
        outs = [self.fresh() for _ in range(k)]
        body = [Node("if", (), (left,), blocks=([Node("yield")], [Node("break", (), tuple(names))]), line=p.line), *q.out]
        p.one(base)
        start = p.one(exponent)
        p.out.append(Node("loop", tuple(outs), (1, *[0]*(k-1), start), {"vars": (*names, left), "bound": p.hi(exponent)+1,
                          "measure": left, "solver": "power", "below": spelled(p, base), "above": spelled(p, exponent)},
                          (body,), p.line))
        return outs

    def saturated(self, p, base, exponent, cap, k):
        """min(base^exponent, cap+1) by repeated squaring, for results of any size."""
        from .solve import spelled
        top, names, squares, left = lit(cap+1), *([self.fresh() for _ in range(k)] for _ in "rb"), self.fresh()
        most = (1 << 256*k)-1
        q = Path(self, p)
        x, y = word(names, min(cap+1, most)), word(squares, min(cap+1, most))
        clamp = lambda t: ite(compare("le", t, lit(cap)), t, top)
        odd = word((q.op("and", left, 1),), 1)
        nxt = q.words(ite(compare("eq", odd, ONE), clamp(mul(x, y)), x), k)
        q.emit("continue", *nxt, *q.words(clamp(mul(y, y)), k), q.op("shr", 1, left))
        outs = [self.fresh() for _ in range(k)]
        body = [Node("if", (), (left,), blocks=([Node("yield")], [Node("break", (), tuple(names))]), line=p.line), *q.out]
        start = p.words(base if p.hi(base) <= cap else clamp(base), k)
        p.out.append(Node("loop", tuple(outs), (1, *[0]*(k-1), *start, p.one(exponent)), {
            "vars": (*names, *squares, left), "bound": p.hi(exponent).bit_length()+1, "measure": left,
            "solver": "power", "below": spelled(p, base), "above": spelled(p, exponent), "top": cap}, (body,), p.line))
        return outs

    def long_division(self, p, op, a, b, k):
        from .solve import long_division
        return long_division(self, p, op, a, b, k)

    # Expressions
    def expr(self, p, st, e):
        """The term of an expression and the conditions under which it has a value."""
        if isinstance(e, int):
            return lit(e), []
        op = e[0]
        if op == "var":
            return st.env[e[1]], []
        if op == "ctx":
            if e[1] == "value" and not self.payable:
                return ZERO, []
            return term("ctx", e[1], self.widest.get(e[1], MAX)), []
        if op == "read":
            keys, obls = [], []
            for k in e[2]:
                t, o = self.expr(p, st, k)
                keys.append(p.simplify(t))
                obls += o
            if self.first:
                return ZERO, obls
            return self.read(p, e[1], tuple(keys), st.base), obls
        if op == "ite":
            c, oc = self.expr(p, st, e[1])
            c = p.simplify(c)
            if value(c) is not None:
                x, o = self.expr(p, st, e[2] if value(c) else e[3])
                return x, oc + o
            x, ox = self.expr(p, st, e[2])
            y, oy = self.expr(p, st, e[3])
            return ite(c, x, y), oc + ([("if", c, ox, oy)] if ox or oy else [])
        a, oa = self.expr(p, st, e[1])
        b, ob = self.expr(p, st, e[2])
        o = oa + ob
        if op == "sub":
            return sub(a, b), o + [("need", compare("le", b, a))]
        if op in ("div", "mod"):
            return (div if op == "div" else mod)(a, b), o + [("need", compare("lt", ZERO, b))]
        if op == "pow":
            if value(b) is None:
                return term("pow", a, b), o
            return power(a, value(b)), o
        if op in ("eq", "lt", "le"):
            return compare(op, a, b), o
        return {"add": add, "mul": mul}[op](a, b), o

    def read(self, p, table, keys, version):
        t = term("read", table, keys, version)
        if (t, "seen") not in p.safe:
            p.safe.add((t, "seen"))
            self.instances(p, t)
        return t

    def oblige(self, p, obls):
        """Fail with empty data unless all conditions hold."""
        for o in obls:
            if o[0] == "need":
                c = p.simplify(o[1])
                if value(c) == 1 or c.op == "le" and p.leq(*c.args):
                    continue
                p.demand(c)
            else:
                _, c, x, y = o
                c = p.simplify(c)
                if value(c) is not None:
                    self.oblige(p, x if value(c) else y)
                    continue
                arms = []
                for side, os in ((True, x), (False, y)):
                    q = Path(self, p)
                    q.assume(c, side)
                    if not q.dead:
                        self.oblige(q, os)
                    arms.append(q)
                if any(q.out for q in arms):
                    flag = p.truth(c)
                    p.out.append(Node("if", (), (flag,), line=p.line,
                                      blocks=tuple(q.out + [Node("yield")] for q in arms)))
                    needs_note(p, p, [o])

    def eval(self, p, st, e):
        t, o = self.expr(p, st, e)
        self.oblige(p, o)
        t = p.simplify(t)
        p.refine(t)
        if t.op == "ite" and any(x[0] == "if" and p.simplify(x[1]) is t.args[0] for x in o):
            # Its checks depend on the same condition. Computed here, both become one conditional.
            p.words(t)
        return t

    def need(self, p, st, e, why=None):
        """A requirement. Conjuncts are separate so that later ones know the earlier."""
        if isinstance(e, list) and e[0] == "ite" and e[3] == 0:
            self.need(p, st, e[1], why)
            return self.need(p, st, e[2], why)
        self.insist(p, st, self.eval(p, st, e), why)

    def insist(self, p, st, t, why):
        c = p.simplify(t)
        if value(c) or c.op == "le" and p.leq(*c.args):
            return
        if parts := p.both(c):
            for x in parts:
                self.insist(p, st, x, why)
            return
        reason = None
        if why and why[0] == "invalid":
            raise IRError(f"line {p.line}: `else invalid` describes code that exists already. The compiler never writes INVALID")
        if why and why[0] == "text":
            reason = {"reason": why[1]}, (), []
        elif why:
            q = Path(self, p)
            q.assume(c, False)
            args = []
            for a, (_, top, _) in zip(why[2], flat(self.errors[why[1]]["inputs"])):
                x = self.eval(q, st, a)
                self.fit(q, x, top)
                args.append(x)
            reason = {"error": why[1]}, tuple(wires(q, args, self.errors[why[1]]["inputs"])), q.out
        if value(c) == 0:
            p.dead = True
        p.guard(p.truth(c), reason)
        if any(u.op == "ite" for u in subterms(c).values()):
            # Only one arm of the choice may have to test it, and it holds for both where they meet.
            needs_note(p, p, [("need", c)])
        p.assume(c)

    def fit(self, p, t, top):
        if p.hi(t) > top:
            p.demand(compare("le", t, lit(top)))

    # Invariants as facts about the state before the method
    def facts(self, p, st):
        if self.payable:
            # The balance at entry includes the payment.
            p.assume(compare("le", term("ctx", "value", MAX), term("ctx", "balance", MAX)))
        if self.first:
            return
        for i in self.spec["invariants"]:
            rule = i["rule"]
            if rule[0] == "holds":
                for c in self.conjuncts(rule[1]):
                    t, _ = self.expr(p, State([], base=st.base), c)
                    p.assume(t)

    @staticmethod
    def conjuncts(e):
        if isinstance(e, list) and e[0] == "ite" and e[3] == 0:
            return [*Stock.conjuncts(e[1]), *Stock.conjuncts(e[2])]
        return [e]

    def instances(self, p, t):
        """Instances of quantified rules that mention this place."""
        from .solve import named, plain
        table, keys, version = t.args
        for i in self.spec["invariants"]:
            rule = i["rule"]
            if rule[0] == "sum" and rule[1] == table:
                total, _ = self.expr(p, State([], base=version), rule[2])
                p.assume(compare("le", t, total))
            if rule[0] == "adds" and plain(rule[3]) == table:
                env = named(rule[3][2], keys, len(rule[1]))
                total, _ = self.expr(p, State(env, base=version), rule[4])
                p.assume(compare("le", t, total))
            if rule[0] == "every":
                for pattern in self.patterns(rule[2], table):
                    env = [None]*len(rule[1])
                    for k, x in zip(pattern, keys):
                        if isinstance(k, list) and k[0] == "var":
                            env[k[1]] = x
                    if None not in env:
                        for c in self.conjuncts(rule[2]):
                            u, _ = self.expr(p, State(env, base=version), c)
                            p.assume(u)

    def patterns(self, e, table):
        if not isinstance(e, list):
            return []
        out = [e[2]] if e[0] == "read" and e[1] == table else []
        for x in e[1:]:
            if isinstance(x, list):
                for y in (x if x and isinstance(x[0], list) else [x]):
                    out += self.patterns(y, table) if isinstance(y, list) and y and isinstance(y[0], str) else []
        return out

    # Bodies
    def run(self, p, st, steps, later, tail):
        """Lower a block. None means that every path has ended."""
        for i, s in enumerate(steps):
            if p.dead:
                return self.dead(p)
            op = s["op"]
            p.line = self.line = s.get("line", p.line)
            rest = steps[i+1:]
            if op == "restore":
                st.env = st.env[:s["length"]]
            elif op == "bind":
                st.env.append(self.eval(p, st, s["value"]))
            elif op == "choose":
                from .solve import choose
                top = ceiling(rest, len(st.env)) if s["choice"] == "least" else None
                near = None if top else suggestion(rest, len(st.env))
                self.guess = lambda: near and self.harmless(p, st, near)
                st.env.append(choose(self, p, st, s["choice"], s["test"], top and (lambda: self.eval(p, st, top))))
                self.guess = lambda: None
            elif op == "require":
                self.need(p, st, s["test"], s["why"])
            elif op == "write":
                keys = tuple(self.eval(p, st, k) for k in s["keys"])
                kind, arg = s["change"]
                amount = arg if kind == "solve" else self.eval(p, st, arg)
                st.updates.append(Update(s["table"], keys, kind, amount, line=p.line))
            elif op == "emit":
                self.emit(p, st, s)
            elif s.get("why") and op in ("call", "send", "create"):
                raise IRError(f"line {p.line}: the reason behind this call cannot be compiled yet")
            elif op == "call":
                self.call(p, st, s, self.scan(rest) | later)
            elif op == "send":
                if "gas" in s:
                    raise IRError(f"line {p.line}: a payment with a limit of gas describes code that exists already. The compiler "
                                  "always passes all gas")
                self.send(p, st, s, self.scan(rest) | later)
            elif op == "create":
                self.create(p, st, s, self.scan(rest) | later)
            elif op == "inline":
                args = [self.eval(p, st, a) for a in s["args"]]
                key = self.site(p, st, s)
                # What the caller knows. The body learns more from its own tests.
                before, bounds = nodes(p.out), [p.bounds(a) for a in args]
                site = self.plan.get(key) if key and self.plan else None
                if site and site.count > 1 and site.size >= SHARE and all(
                        lo <= a and b <= hi for (a, b), (lo, hi) in zip(bounds, site.bounds)):
                    st.env += self.perform(p, st, s, args, key)
                    continue
                inner = st.copy()
                inner.env, inner.around = list(args), (*st.around, *st.env)
                r = self.run(p, inner, s["body"], self.scan(rest) | later, False)
                if r is None:
                    return None
                for name in ("updates", "base", "lock", "credited", "logs"):
                    setattr(st, name, getattr(inner, name))
                st.env += r.values or []
                if key:
                    site = self.sites.setdefault(key, Site(bounds=bounds))
                    site.count += 1
                    site.size = max(site.size, nodes(p.out)-before+self.pending(p, r.values or []))
                    site.bounds = [(min(a, c), max(b, d)) for (a, b), (c, d) in zip(site.bounds, bounds)]
            elif op == "return":
                values = [self.eval(p, st, v) for v in s["values"]]
                if tail:
                    self.finish(p, st, values)
                    return None
                return Result(values)
            elif op == "branch":
                r = self.branch(p, st, s, rest, later, tail)
                if r != "next":
                    return r
            else:
                raise IRError(f"unknown step {op}")
        if tail:
            if p.dead:
                return self.dead(p)
            self.finish(p, st, [])
            return None
        return Result()

    def pending(self, p, values):
        """Nodes that it still takes to compute these values, for the pass that counts.

        They are emitted for a trial, and nothing of it stays.
        """
        if self.plan is not None:
            return 0
        kept = dict(self.uses), dict(self.solvers), dict(self.functions), list(self.notes), self.count, self.estimated
        q = Path(self, p)
        try:
            for v in values:
                q.words(v)
        except IRError:
            q.out = []      # a value that nobody uses may be too wide for the code
        self.uses, self.solvers, self.functions, self.notes, self.count, self.estimated = kept
        return nodes(q.out)

    def harmless(self, p, st, e):
        """The value of an expression, or None if it could be undefined."""
        t, obls = self.expr(p, st, e)
        return None if obls else t

    def site(self, p, st, s):
        """The context in which a transition could be shared, or None."""
        body = self.scan(s["body"])
        if body.writes or self.windows or self.first or any(t in p.versions for t in body.reads):
            return None
        value = self.payable and "value" in body.ambient
        return s["name"], json.dumps(s["body"], sort_keys=True), value

    def perform(self, p, st, s, args, key):
        """Call a transition compiled as a function. It knows its arguments only by their bounds."""
        balance = term("ctx", "balance", MAX)
        body = self.scan(s["body"])
        ambient = "balance" in body.ambient
        if body.emits or body.calls:
            self.flush(p, st)
        if body.calls and self.locked and not self.view and not st.lock:
            # The caller sets the lock, so that views can use the same code.
            p.emit("tstore", 1, family=ir.LOCK, field="")
            st.lock = 1
        if key not in self.transitions:
            q = Path(self)
            q.line = p.line
            names, env = [], []
            for i, (lo, hi) in enumerate(self.plan[key].bounds):
                xs = tuple(f"a{i}_{j}" for j in range(max(1, (hi.bit_length()+255)//256)))
                names += xs
                env.append(word(xs, hi))
                q.floor(env[-1], lo)
            if ambient:
                names.append("held")
                q.done[balance] = {0: "held"}
            inner = State(env, base=st.base, lock=st.lock)
            self.facts(q, inner)
            view, self.view = self.view, True
            r = self.run(q, inner, s["body"], Later(), False)
            self.view = view
            self.flush(q, inner)
            if r is None:
                raise IRError(f"line {p.line}: {s['name']} never returns")
            shape = [(q.width(v), *q.bounds(v)) for v in r.values or []]
            flat = [w for v, (k, _, _) in zip(r.values or [], shape) for w in q.words(v, k)]
            q.emit("return", *flat)
            if owes(q.out, self.functions):
                first = Path(self)
                first.line = p.line
                first.granted(env, self.plan[key].bounds)
                q.out[:0] = first.out
            self.transitions[key] = self.function(s["name"], names, len(flat), q.out), shape
        name, shape = self.transitions[key]
        words = [w for a, (_, hi) in zip(args, self.plan[key].bounds) for w in p.words(a, max(1, (hi.bit_length()+255)//256))]
        if ambient:
            words.append(p.one(balance))
        out, values = [], []
        for k, lo, hi in shape:
            xs = tuple(self.fresh() for _ in range(k))
            out += xs
            values.append(word(xs, hi))
            p.floor(values[-1], lo)
        p.emit("invoke", *words, out=out, function=name)
        return values

    def dead(self, p):
        """A point that no admitted state reaches."""
        p.emit("revert")
        return None

    def branch(self, p, st, s, rest, later, tail):
        c = self.eval(p, st, s["test"])
        c = p.simplify(c)
        if value(c) is not None:
            steps = s["yes"] if value(c) else s["no"]
            r = self.run(p, st, [*steps, {"op": "restore", "length": len(st.env)}, *rest], later, tail)
            return r
        arms = s["yes"], s["no"]
        inner = self.scan(s["yes"]) | self.scan(s["no"])
        if inner.emits or inner.calls:
            self.flush(p, st)
        after = self.scan(rest) | later
        split = inner.returns
        if split:
            mark = {"op": "restore", "length": len(st.env)}
            arms = [*s["yes"], mark, *rest], [*s["no"], mark, *rest]
            after = later
        # Entry values that an arm may overwrite are loaded here if they are still needed.
        written = {t for t, _ in inner.writes}
        known = self.live(st)
        if written:
            for t in known:
                if isinstance(t, Term):
                    for x in subterms(t).values():
                        if x.op == "read" and self.sources(x.args[0]) & written:
                            p.one(x)
        if inner.calls and "balance" in (inner | after).ambient:
            p.one(term("ctx", "balance", MAX))
        flag = p.truth(c)
        paths, states, results = [], [], []
        for steps, side in zip(arms, (True, False)):
            q, t = Path(self, p), st.copy()
            q.assume(c, side)
            r = self.run(q, t, steps, after, tail and split)
            if r is not None and not split:
                if inner.emits:
                    self.flush(q, t)
                self.settle(q, t, len(st.updates), after)
            paths.append(q)
            states.append(t)
            results.append(r)
        if results[0] is None or results[1] is None:
            if results[0] is results[1]:
                p.out.append(Node("if", (), (flag,), blocks=tuple(q.out for q in paths), line=p.line))
                return None
            # The open arm continues after the conditional, so it moves out of it.
            i = 0 if results[1] is None else 1
            closed = paths[1-i].out
            if ends(closed):
                blocks = ([Node("yield")], closed) if i == 0 else (closed, [Node("yield")])
                p.out.append(Node("if", (), (flag,), blocks=blocks, line=p.line))
                q = paths[i]
                p.out += q.out
                for name in ("done", "low", "high", "truths", "safe", "below", "versions"):
                    setattr(p, name, getattr(q, name))
                n = len(st.env)
                self.adopt(st, states[i])
                st.env = st.env[:n]
                return results[i] if split else "next"
            raise IRError(f"line {p.line}: one arm of a branch ends inside an inlined transition")
        n = len(st.env)
        values = self.join(p, flag, c, st, paths, states, results)
        st.env = st.env[:n]
        return Result(values) if split else "next"

    @staticmethod
    def adopt(st, other):
        for name in State.__dataclass_fields__:
            setattr(st, name, getattr(other, name))

    def settle(self, p, st, common, later):
        """Write the updates of one arm now if nobody can tell the difference."""
        keep = st.updates[:common]
        mine = st.updates[common:]
        pending = {}
        for u in st.updates:
            pending.setdefault(u.table, []).append(u)
        # The checks of a computed field come at the end and need the old values of its sources.
        waits = {s for t in {*pending, *(name for name, _ in later.writes)} if t in self.gone for s in {t} | self.sources(t)}
        for i, u in enumerate(mine):
            t = u.table
            kinds = {k for name, k in later.writes if name == t}
            alone = all(v is u or u.kind == v.kind or self.apart(p, u.keys, v.keys) for v in pending[t])
            # A change of an arm inside of this one happens only under its condition, and `commit` knows how to write that.
            early = (u.cond is None and t not in waits and u.kind != "solve" and "solve" not in {k for _, k in later.writes} and t not in later.reads
                     and not later.window and not self.windows and "set" not in kinds and alone
                     and not any(v.kind == "solve" for v in st.updates))
            if u.kind == "set":
                early = early and not kinds
            if u.kind == "sub":
                early = early and t not in st.credited
            if u.kind == "add":
                early = early and "sub" not in kinds
            new = None
            if early:
                cur = self.current(p, st, t, u.keys)
                new = self.changed(p, cur, u)
                fails = u.kind == "sub" and not p.leq(u.amount, cur) or p.hi(new) > self.table_bound(t)
                early = not (later.typed and fails)
            if not early:
                keep.append(u)
                continue
            # The other changes mean the value from before this one, as in `c = 0  b -= c`.
            waiting = [x for v in (*keep, *mine[i+1:]) for x in (*v.keys, v.amount, v.cond)] + [x for _, args, _ in st.logs for x in args]
            for x in [x for w in waiting if isinstance(w, Term) for x in subterms(w).values()]:
                if x.op == "read" and t in self.sources(x.args[0]):
                    p.one(x)
            self.apply(p, st, u.table, u.keys, new, [u])
        st.updates = keep

    @staticmethod
    def apart(p, a, b):
        return any(value(p.simplify(compare("eq", x, y))) == 0 for x, y in zip(a, b))

    def current(self, p, st, table, keys, version=None):
        """The value a place holds now, which is not the entry value once the table was written."""
        v = p.versions.get(table, st.base) if version is None else version
        if self.first and v == 0:
            return ZERO
        return self.read(p, table, keys, v) if v == st.base else term("read", table, keys, v)

    def changed(self, p, cur, u):
        return {"set": lambda: u.amount, "add": lambda: add(cur, u.amount), "sub": lambda: sub(cur, u.amount)}[u.kind]()

    def apply(self, p, st, table, keys, new, us):
        """Check and write one place."""
        cur = self.current(p, st, table, keys)
        for u in us:
            if u.kind == "sub":
                self.oblige(p, [("need", compare("le", u.amount, cur))])
        self.range(p, table, new, us)
        self.store(p, table, keys, new)
        p.versions[table] = self.version()
        if any(u.kind == "add" for u in us):
            st.credited |= {table}

    def range(self, p, table, new, us):
        """The new value of a field fits its type. US are its updates, and the last one that raises it has the line for the author."""
        top = bound_of(self.tables[table]["value"])
        if top is not None:
            self.fit(p, new, top)
        elif p.hi(new) > self.table_bound(table) and table not in self.gone:
            if (self.first and table in self.immutable and p.hi(new) < 1 << 512 and "." not in table
                    and not self.tables[table]["keys"] and self.homes[table] == table):
                self.double.add(table)
            place = table, raised(us) or p.line
            if place not in self.large:
                self.large.append(place)
            self.note(p, GROWS.format(table))
            if self.probe:
                log = Node("log", (), (self.large.index(place),), {"event": excess.EVENT}, line=p.line)
                p.out.append(Node("if", (), (p.truth(compare("le", new, lit(MAX))),), line=p.line,
                                  blocks=([Node("yield")], [log, Node("yield")])))

    def join(self, p, flag, c, st, paths, states, results):
        """Merge two finished arms: result values, waiting updates and the lock."""
        common = len(st.updates)
        while common and not all(len(t.updates) >= common and t.updates[common-1] is st.updates[common-1] for t in states):
            common -= 1
        rows = []           # pairs of terms, one per arm
        rebuilds = []       # (update, key rows, amount row, condition row). A term stands for itself.
        a, b = (t.updates[common:] for t in states)
        a, b = list(a), list(b)

        def row(x, y):
            rows.append((x, y))
            return len(rows)-1
        for u in a:
            twin = next((v for v in b if (v.table, v.kind) == (u.table, u.kind) and v.cond is u.cond is None
                         and u.kind != "solve"), None)
            if twin is not None:
                b.remove(twin)
                rebuilds.append((u, [row(x, y) for x, y in zip(u.keys, twin.keys)], row(u.amount, twin.amount), None))
            else:
                self.single(p, paths, u, 0, c, row, rebuilds)
        for v in b:
            self.single(p, paths, v, 1, c, row, rebuilds)
        values = [x.values or [] for x in results]
        shown = [row(x, y) for x, y in zip(*values)]
        locks = row(lit(states[0].lock), lit(states[1].lock)) if states[0].lock != states[1].lock else None
        if locks is not None:
            top = max(t.lock for t in states)
            for q, t in zip(paths, states):
                if t.lock != top:
                    q.emit("tstore", top, family=ir.LOCK, field="")
                    t.lock = top
        words = [[], []]
        widths = []
        for x, y in rows:
            k = 1 if x is y else max(paths[0].width(x), paths[1].width(y))
            widths.append(k)
            for q, t, w in zip(paths, (x, y), words):
                if x is not y:
                    w += q.words(t, k)
        # Facts that hold in both arms survive.
        names = p.join(flag, paths, words)
        terms, at = [], 0
        for (x, y), k in zip(rows, widths):
            if x is y:
                terms.append(x)
                continue
            t = word(names[at:at+k], max(paths[0].hi(x), paths[1].hi(y)))
            p.floor(t, min(paths[0].lo(x), paths[1].lo(y)))
            at += k
            terms.append(t)
        p.common_facts(*paths)
        for q in paths:
            for table, v in q.versions.items():
                if v != p.versions.get(table):
                    p.versions[table] = self.version()
        shown_ = lambda r: r if isinstance(r, Term) else terms[r]
        st.updates = st.updates[:common] + [
            Update(u.table, tuple(shown_(k) for k in keys), u.kind, u.amount if amount is None else shown_(amount),
                   None if cond is None else shown_(cond), u.line) for u, keys, amount, cond in rebuilds]
        st.lock = states[0].lock
        st.base = states[0].base
        st.credited = states[0].credited | states[1].credited
        return [terms[i] for i in shown]

    @staticmethod
    def single(p, paths, u, side, c, row, rebuilds):
        """An update of one arm. What was known before the branch needs no merging."""
        inside = defined(paths[side].out)

        def pick(t):
            if t is not None and all(x in p.done or x.op != "read" and not (x.op == "word" and inside & set(x.args[0]))
                                     for x in subterms(t).values()):
                return t
            return row(t, ZERO) if side == 0 else row(ZERO, t)
        keys = [pick(k) for k in u.keys]
        amount = pick(u.amount) if isinstance(u.amount, Term) else None
        cond = (c if side == 0 else negate(c)) if u.cond is None else row(u.cond, ZERO) if side == 0 else row(ZERO, u.cond)
        rebuilds.append((u, keys, amount, cond))

    # Effects
    def emit(self, p, st, s):
        e = self.events[s["event"]]
        args = [self.eval(p, st, a) for a in s["args"]]
        for a, (_, top, _) in zip(args, flat(e["inputs"])):
            self.fit(p, a, top)
        st.logs.append((s["event"], args, p.line))

    def flush(self, p, st):
        """Events are written after the checks, since a call that fails should not pay for them."""
        line = p.line
        for name, args, p.line in st.logs:
            p.emit("log", *wires(p, args, self.events[name]["inputs"]), event=name)
        p.line = line
        st.logs = []

    def entrance(self, p, st, s, later):
        """What must be settled before other code runs."""
        if "balance" in later.ambient or any(x.op == "ctx" and x.args[0] == "balance"
                                             for t in self.live(st) for x in subterms(t).values()):
            p.one(term("ctx", "balance", MAX))
        during = s.get("during")
        if during:
            for t in self.live(st):
                p.words(t)
            self.commit(p, st)
        self.flush(p, st)
        lock = self.windows[tuple(during)] if during else 1
        if self.locked and not self.view and not self.first and st.lock != lock:
            p.emit("tstore", lock, family=ir.LOCK, field="")
            st.lock = lock
        return bool(during)

    def live(self, st):
        return [t for t in [*st.around, *st.env, *(x for u in st.updates for x in (*u.keys, u.amount, u.cond)),
                            *(x for _, args, _ in st.logs for x in args)]
                if isinstance(t, Term)]

    def reopen(self, p, st):
        """The state may have changed during the call. The invariants hold again."""
        st.base = self.version()
        p.versions = {t: st.base for t in self.tables}
        st.credited = frozenset()
        self.facts(p, st)

    def call(self, p, st, s, later):
        m = s["method"]
        target = self.eval(p, st, s["target"])
        args = [self.eval(p, st, a) for a in s["args"]]
        amount = self.eval(p, st, s["value"])
        for a, (_, top, _) in zip(args, flat(m["inputs"])):
            self.fit(p, a, top)
        self.fit(p, amount, MAX)
        xs = [p.one(target), p.one(amount), *wires(p, args, m["inputs"])]
        opened = self.entrance(p, st, s, later)
        outs = flat(m["outputs"])
        # Literals stay in the function. Without ether, for one, the call is much cheaper.
        shape = json.dumps([m["signature"], m["view"], m["outputs"], [x if isinstance(x, int) else None for x in xs]])
        if shape not in self.asked:
            q = Path(self)
            q.line = p.line
            names = [x if isinstance(x, int) else f"x{i}" for i, x in enumerate(xs)]
            q.emit("return", *self.ask(q, names, m, outs))
            self.asked[shape] = self.function("ask", [x for x in names if isinstance(x, str)], sum(2 if abi == PAIR else 1 for abi, _, _ in outs), q.out)
        words = [self.fresh() for _ in range(sum(2 if abi == PAIR else 1 for abi, _, _ in outs))]
        p.emit("invoke", *(x for x in xs if not isinstance(x, int)), out=tuple(words), function=self.asked[shape])
        if opened:
            self.reopen(p, st)
        for abi, top, flag in outs:
            r, words = (words[:2], words[2:]) if abi == PAIR else (words[:1], words[1:])
            st.env.append(word(r[::-1], 1 if flag and len(outs) == 1 else top))

    def ask(self, p, xs, m, outs):
        """Send one call and check what comes back. The words of the answer."""
        replies = [[self.fresh() for _ in range(2 if abi == PAIR else 1)] for abi, _, _ in outs]
        ok, size, *ws = names = [self.fresh(), self.fresh(), *(w for r in replies for w in r)]
        p.emit("staticcall" if m["view"] else "call", *xs, out=names, signature=m["signature"])
        p.guard(ok)
        # A call to an address without code succeeds in the EVM and fails in the
        # specification. Only empty return data leaves the question open, and
        # the answer is the same after the call, when the address is warm.
        silent = Path(self, p)
        code = self.fresh()
        silent.emit("extcodesize", xs[0], out=(code,))
        silent.guard(silent.op("ne", code, 0))
        if not outs:
            p.out += silent.out
        if len(outs) == 1 and outs[0][2]:
            q = Path(self, p)
            q.guard(q.op("ge", size, 32))
            q.guard(q.op("lt", ws[0], 2))
            v = self.fresh()
            p.out.append(Node("if", (v,), (size,), line=p.line,
                              blocks=(q.out + [Node("yield", (), (ws[0],))], silent.out + [Node("yield", (), (1,))])))
            return [v]
        if outs:
            p.guard(p.op("ge", size, 32*len(ws)))
        for r, (abi, top, _) in zip(replies, outs):
            if behind(abi):
                p.guard(p.op("iszero", p.op("shl", 256-behind(abi), r[0])))
                r[0] = p.op("shr", behind(abi), r[0])
            else:
                self.fit(p, word(r[::-1], (1 << 256*len(r))-1), top)
        return [w for r in replies for w in r]

    def send(self, p, st, s, later):
        target = self.eval(p, st, s["target"])
        amount = self.eval(p, st, s["value"])
        self.fit(p, amount, MAX)
        xs = p.one(target), p.one(amount)
        opened = self.entrance(p, st, s, later)
        ok, size = self.fresh(), self.fresh()
        p.emit("call", *xs, out=(ok, size), signature="")
        p.guard(ok)
        if opened:
            self.reopen(p, st)

    def create(self, p, st, s, later):
        args = [self.eval(p, st, a) for a in s["args"]]
        amount = self.eval(p, st, s["value"])
        for a, (_, top, _) in zip(args, flat(s["inputs"])):
            self.fit(p, a, top)
        self.fit(p, amount, MAX)
        xs = [p.one(amount), *wires(p, args, s["inputs"])]
        self.entrance(p, st, s, later)
        v = self.fresh()
        p.emit("create", *xs, out=(v,), name=s["contract"])
        p.guard(p.op("ne", v, 0))
        st.env.append(word((v,), (1 << 160)-1))

    # The end of a method
    def finish(self, p, st, values):
        # Strings are lists of words here, all other results are words already.
        parts, values = [], list(values)
        for s in self.outputs:
            for _ in range(s.get("count", 1)):
                if texts.is_text(s["type"]):
                    n = 1+texts.size(s["type"])
                    self.fit(p, values[0], s["type"][1])
                    parts.append(values[:n])
                    if st.updates:
                        for v in values[:n]:
                            p.one(v)
                    values = values[n:]
                    continue
                one = [s | {"count": 1}]
                self.fit(p, values[0], flat(one)[0][1])
                parts += wires(p, [values.pop(0)], one)
        self.commit(p, st)
        if st.lock:
            p.emit("tstore", self.held, family=ir.LOCK, field="")
        self.reply(p, parts, [])

    def reply(self, p, parts, sizes):
        """Return the results. Each number of data words has its own exit, so that every size is a literal."""
        strings = [x for x in parts if isinstance(x, list)]
        if len(sizes) < len(strings):
            length, *data = strings[len(sizes)]
            for n in range(len(data)+1):
                short = p.simplify(compare("le", length, lit(32*n)))
                if n == len(data) or value(short) == 1:
                    return self.reply(p, parts, sizes+[n])
                if value(short) == 0:
                    continue
                yes, no = Path(self, p), Path(self, p)
                yes.assume(short)
                no.assume(short, False)
                self.reply(yes, parts, sizes+[n])
                p.out.append(Node("if", (), (p.truth(short),), line=p.line, blocks=(yes.out, no.out)))
                p = no
        heads, tail, sizes = [], [], iter(sizes)
        for x in parts:
            if isinstance(x, list):
                heads.append(32*(len(parts)+len(tail)))
                tail += [p.one(v) for v in x[:1+next(sizes)]]
            else:
                heads.append(x)
        p.emit("return", *heads, *tail)

    def decode(self, p, head, type):
        """A string argument: any offset, no more bytes than allowed, and whatever follows its end is ignored."""
        length, size = self.fresh(), self.fresh()
        p.guard(p.op("iszero", p.op("shr", 64, head)))
        p.emit("argword", head, out=(length,))
        p.guard(p.op("le", length, type[1]))
        p.emit("argsize", out=(size,))
        p.guard(p.op("ge", size, p.op("add", p.op("add", head, 32), length)))
        out, n = [word((length,), type[1])], texts.size(type)
        for i in range(n):
            raw, end = self.fresh(), 32*(i+1)
            p.emit("argword", p.op("add", head, end), out=(raw,))
            free = p.op("sub", end, length)         # bytes of this word after the end of the string
            if i < n-1:
                free = p.op("mul", free, p.op("lt", length, end))
            bits = p.op("shl", 3, free)
            out.append(word((p.op("shl", bits, p.op("shr", bits, raw)),), MAX))
        return out

    def commit(self, p, st):
        if any(u.kind == "solve" for u in st.updates):
            from .solve import complete
            complete(self, p, st)
        places = {}
        self.unstored(p, st)
        for u in st.updates:
            keys = tuple(p.simplify(k) for k in u.keys)
            places.setdefault(u.table, {}).setdefault((keys, u.cond), []).append(u)
        # Bounded tables come first, since their range checks may bound the others.
        order = sorted(places, key=lambda t: bound_of(self.tables[t]["value"]) is None)
        plans = []
        for table in order:
            group = places[table]
            single = all(self.apart(p, a, b) or a == b and ca is not cb and self.exclusive(p, ca, cb)
                         for i, (a, ca) in enumerate(group) for b, cb in list(group)[:i])
            if single:
                # Distinct places keep their value while the others are written.
                now = p.versions.get(table, st.base)
                plans += [(table, k, cond, us, now) for (k, cond), us in group.items()]
            else:
                for kinds in (("sub",), ("set",), ("add",)):
                    plans += [(table, k, cond, part, None) for (k, cond), us in group.items()
                              if (part := [u for u in us if u.kind in kinds])]
        for table, keys, cond, us, _ in plans:
            for u in us:
                for t in (*keys, u.amount):
                    p.one(t) if p.hi(t) <= MAX else p.words(t)
        # First every check that does not depend on another write, then the places
        # with a check of their own, and the plain writes last. A failing call should
        # pay for as little as possible, so a check of loaded values comes before a load.
        seen, checked = set(), {}
        for plan in plans:
            table, keys, cond, us, now = plan
            debits = [u.amount for u in us if u.kind == "sub"]
            if debits and (now is not None or table not in seen):
                owed = ZERO
                for x in debits:
                    owed = add(owed, x)
                covered = compare("le", owed, self.current(p, st, table, keys, now))
                if all(x in p.done for t in (cond or ONE, covered) for x in subterms(t).values() if x.op == "read"):
                    p.demand(covered if cond is None else ite(cond, covered, ONE))
                    checked[id(plan)] = covered
            seen.add(table)
        seen = set()
        for table, keys, cond, us, now in plans:
            if cond is None and (now is not None or table not in seen):
                self.total(p, st, table, keys, us, now)
            seen.add(table)
        risky = {table for table, _, cond, us, _ in plans if cond is not None and (
            bound_of(self.tables[table]["value"]) is not None or any(u.kind == "sub" for u in us))}
        risky -= {plan[0] for plan in plans if id(plan) in checked and bound_of(self.tables[plan[0]]["value"]) is None}
        plans.sort(key=lambda plan: plan[0] not in risky)
        line = p.line
        for name, args, p.line in st.logs:
            wires(p, args, self.events[name]["inputs"])
        p.line = line
        for plan in plans:
            table, keys, cond, us, now = plan
            q = p if cond is None else Path(self, p)
            if cond is not None:
                q.assume(cond)
            if id(plan) in checked:
                q.assume(checked[id(plan)])
            self.store(q, table, keys, self.total(q, st, table, keys, us, now))
            if cond is not None:
                p.out.append(Node("if", (), (p.truth(cond),), line=p.line, blocks=(q.out + [Node("yield")], [Node("yield")])))
            p.versions[table] = self.version()
        st.updates = []
        self.flush(p, st)

    def covered(self, p, st, table, owed, cur):
        """Whether the entries that a method changes cover this debit of their sum. What it takes from an entry is never
        more than the entry, and entries at different keys together are at most the sum. A debit of an entry that is not
        covered makes the call fail in any case."""
        us = [u for u in st.updates if u.table == computed.summed(self.gone[table])]
        q = Path(self, p)
        places = {}
        for u in us:
            places.setdefault(tuple(q.simplify(k) for k in u.keys), []).append(u)
        amount = lambda t, u: t if u.cond is None else ite(u.cond, t, ZERO)
        q.assume(compare("le", q.simplify(reduce(add, [amount(u.amount, u) for u in us if u.kind == "sub"], ZERO)), cur))
        if all(self.apart(q, a, b) for i, a in enumerate(places) for b in list(places)[:i]):
            olds = [self.current(q, st, us[0].table, k) for k in places]
            q.assume(compare("le", q.simplify(reduce(add, olds, ZERO)), cur))
        return q.leq(q.simplify(owed), cur)

    def unstored(self, p, st):
        """Check the updates of computed fields while the other fields still have their old values."""
        for table in self.gone:
            us = [u for u in st.updates if u.table == table]
            amount = lambda u, other=ZERO: u.amount if u.cond is None else ite(u.cond, u.amount, other)
            new = cur = self.current(p, st, table, ())
            owed = reduce(add, [amount(u) for u in us if u.kind == "sub"], ZERO)
            if owed is not ZERO:
                if not computed.summed(self.gone[table]) or not self.covered(p, st, table, owed, cur):
                    self.oblige(p, [("need", compare("le", owed, cur))])
                new = sub(cur, owed)
            for u in us:
                if u.kind == "set":
                    new = amount(u, new)
            new = reduce(add, [amount(u) for u in us if u.kind == "add"], new)
            if us:
                try:
                    self.range(p, table, p.simplify(new), us)
                except computed.Needed as exc:
                    raise computed.Needed(exc.table, raised(us) or exc.line, exc.table == table, exc.where) from exc
                p.versions[table] = self.version()
        st.updates = [u for u in st.updates if u.table not in self.gone]

    def total(self, p, st, table, keys, us, now):
        """The new value of a place. Fails if a debit is not covered or the value does not fit."""
        cur = self.current(p, st, table, keys, now)
        total, owed = cur, ZERO
        for u in us:
            if u.kind == "sub":
                owed = add(owed, u.amount)
        if owed is not ZERO:
            self.oblige(p, [("need", compare("le", owed, cur))])
            total = sub(cur, owed)
        for u in us:
            if u.kind == "set":
                total = u.amount
            elif u.kind == "add":
                total = add(total, u.amount)
        self.range(p, table, total, us)
        return total

    @staticmethod
    def exclusive(p, a, b):
        return False

    # Methods and the program
    def method(self, m, kind):
        self.where, self.entry = m["name"] or kind, m["signature"]
        self.payable, self.outputs, self.view = m["payable"], m["outputs"], m["view"]
        self.first = kind == "constructor"
        params, env = [], []
        p = Path(self)
        p.line = self.line = m["line"]
        for i, s in enumerate(m["inputs"]):
            name = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in s.get("name", "")) or "arg"
            name = f"{name}'{i}"
            params.append((abi_type(s), name))
            names = [n for _, n in ir.flatten(abi_type(s), name)]
            if texts.is_text(s["type"]):
                for n in names:
                    env += self.decode(p, n, s["type"])
                continue
            for abi, top, _ in flat([s]):
                n, names = names[:2 if abi == PAIR else 1], names[2 if abi == PAIR else 1:]
                if behind(abi):     # what stands behind the bytes has been tested with the other types
                    n = [p.op("shr", behind(abi), n[0])]
                t = word(n[::-1], MAX if abi.startswith("int") else wire_of(abi))
                env.append(t)
                self.fit(p, t, top)
        # What the lock is at the end. A method that a call leaves open finds the lock of that call.
        self.held = 0
        if self.locked and not self.first:
            held = self.fresh()
            p.emit("tload", out=(held,), family=ir.LOCK, field="")
            if any(m["name"] in w for w in self.windows):
                self.held = held
            free = p.op("iszero", held)
            for w, i in self.windows.items():
                if m["name"] in w:
                    free = p.op("or", free, p.op("eq", held, i))
            p.guard(free)
        st = State(env)
        self.facts(p, st)
        self.run(p, st, m["body"], Later(), True)
        return ir.Method(m["signature"].partition("(")[0], tuple(params), tuple(abi_type(s) for s in m["outputs"]),
                         "payable" if m["payable"] else "view" if m["view"] else "nonpayable", p.out, m["line"])

    def program(self, *, plan_limbs=False):
        spec = self.spec
        out = ir.Program(spec["name"])
        groups = {}
        out.limbs = self.limbs
        for t in spec["tables"]:
            if t["name"] in self.limbs:
                for suffix in (".lo", ".hi"):
                    f = t["name"] + suffix
                    self.homes[f] = f
                    out.families[f] = ir.Family(f, fields=((f, 256),))
            elif t["name"] not in self.gone:
                groups.setdefault(self.homes[t["name"]], []).append(t)
        for name, ts in groups.items():
            fields = tuple((t["name"], (bound_of(t["value"]) or MAX).bit_length()) for t in ts)
            out.families[name] = ir.Family(name, tuple(self.key_type(k) for k in ts[0]["keys"]), fields)
            if ts[0]["keys"] and all(isinstance(k, list) and k[0] == "index" for k in ts[0]["keys"]):
                out.sizes |= {t["name"]: tuple(k[1] for k in t["keys"]) for t in ts}
        if self.locked:
            out.families[ir.LOCK] = ir.Family(ir.LOCK, (), (("", 256),), True)
        for e in spec["events"]:
            out.events[e["name"]] = ir.Event(e["name"], tuple(abi_type(s) for s in e["inputs"]),
                                             tuple(s["indexed"] for s in e["inputs"]))
        if self.probe:
            out.events[excess.EVENT] = ir.Event(excess.EVENT, ("uint256",), (False,))
        for e in spec["errors"]:
            out.errors[e["name"]] = tuple(abi_type(s) for s in e["inputs"])
        def method(m, kind):
            with ir.located(lambda: (self.where, self.line)):
                return self.method(m, kind)

        out.constructor = method(spec["constructor"], "constructor")
        # Only the constructor can request a second limb. In that case lower()
        # restarts with the wider layout before any method reads the old one.
        if plan_limbs and self.double:
            return None
        out.methods = [method(m, "method") for m in spec["methods"]]
        if spec["receive"]:
            out.receive, out.any = method(spec["receive"], "receive"), spec.get("any", False)
        for table, bits in self.high_bits.items():
            high = table+".hi"
            out.families[high].fields = ((high, bits),)
        out.functions, out.estimated = self.functions, self.estimated
        out.logical = True
        out.windows = {i: list(w) for w, i in self.windows.items()}
        ir.validate(out)
        return out

    @staticmethod
    def key_type(k):
        if k in ("address", "bool", "bytes32"):
            return k
        top = bound_of(k)
        return "uint256" if top is None else f"uint{max(8, (top.bit_length()+7)//8*8)}"


def told(s, spec, gone, clock):
    """The notes of S. Before a line where a total outgrows its slot stands the line that needs the value, because
    without that the total would have no slot and no limit."""
    notes, large = s.notes, {table for table, _ in s.large}
    for table, *sums in computed.candidates(spec, gone) if large else ():
        if table not in large or not computed.summed(sums):
            continue
        try:
            free = Stock(spec, gone=gone | {table: sums}, clock=clock, estimates=s.estimates)
            free.program()
            needed = computed.loose(spec, free.gone, free.large)
        except computed.Needed as exc:
            needed = exc
        except IRError:     # a form that the compiler refuses for another reason says nothing about readers
            continue
        if needed and needed.table == table:
            grows, why = f": {GROWS.format(table)}", f"line {needed.line}: {needed.reader(f'the value of {table}')}, so {table} has a slot"
            if not needed.entry:
                why += ". If only the rule about its sum read it, it would need neither a slot nor a limit"
            notes = [x for n in notes for x in ([f"{n.partition(', ')[0]}, {why}", n] if n.endswith(grows) else [n])]
    return list(dict.fromkeys(notes))


def lower(spec, gone=None, clock=None, slots=False, *, estimates=True):
    """The program and the facts its certificate must prove. `gone` are the fields to compute, see computed.py. With `slots`
    every other field has a slot.

    With `clock` the certificate assumes block times below 2^clock, so the code may do so too.
    With estimates off, use the general root search instead of testing neighbours of a trial value."""
    source, spec, gone = spec, texts.rewrite(spec), gone or {}
    make = partial(Stock, spec, gone=gone, clock=clock, estimates=estimates)
    s = make()
    program = s.program(plan_limbs=not slots)
    # Only the constructor writes these values. No recurrent update can grow
    # the required width on a later call. The certificate checks both limbs.
    wide = []
    if program is None:
        wide = [(t, line) for t, line in s.large if t in s.double]
        make = partial(make, limbs=frozenset(s.double))
        s = make()
        program = s.program()
    if s.uses or any(site.count > 1 for site in s.sites.values()):
        s = make(s)
        program = s.program()
    if needed := computed.loose(spec, gone, s.large):
        raise needed
    def check_rule(gen, body, table, line, calls):
        trial = kept.Trial(gen, body, "constructor")
        if worse := excess.Search(calls, body, lambda storage: trial.breaks(table, storage)).find():
            (rule, text), history, _ = worse
            raise IRError(f"line {line}: a call can break the invariant `{text}` in line {rule}, for example "
                          f"{', then '.join(history) or 'the constructor'}. Write a `require` for it where {table} changes")

    # A second word resolves a width issue, but the constructor can still
    # violate an invariant. Replay its actual writes, including the high word.
    if wide and not excess.creates(spec["constructor"]["body"]):
        mentioned = {t for i in spec["invariants"] if i["rule"][0] in ("holds", "every")
                     for t in kept.tables_of(i["rule"][-1])}
        for table, line in wide:
            if table in mentioned:
                check_rule(s, program, table, line, dict(spec, methods=[], receive=None))
    if s.large and not any(excess.creates(m["body"]) for m in [spec["constructor"], *spec["methods"], spec["receive"]] if m):
        probe = make(probe=True)
        found = excess.Search(spec, probe.program()).find()
        if found:
            table, line = probe.large[found[0]]
            # A sum of entries has no limit, and without a slot it needs none.
            but = ""
            for t, *sums in () if slots else computed.candidates(spec, gone):
                if t == table and computed.summed(sums):
                    try:
                        return lower(source, gone | {t: sums}, clock, estimates=estimates)
                    except computed.Needed as exc:
                        if exc.table == table:
                            but = f". Without a slot it could have any size, but in line {exc.line} {exc.reader('its value')}"
            check_rule(probe, probe.program(), table, line, spec)
            raise IRError(f"line {line}: {table} can need more than one word, for example after {', then '.join(found[1])}{but}")
    kept.check(s, program)
    if not slots:
        s.notes = told(s, spec, gone, clock)
    program.others = () if slots else tuple(partial(lower, source, gone | {t: sums}, clock, estimates=estimates) for t, *sums in computed.candidates(spec, gone))
    program.clock = clock
    program.assignments = frozenset(s.assignments - {f for f, k in scan(spec["constructor"]["body"]).writes if k != "set"})
    program.notes, program.tops = s.notes, share.widths(spec, [t["name"] for t in source["tables"] if texts.is_text(t["value"])], program.coordinates)
    return program, s.notes


def load(path):
    text = open(path).read()
    if text.lstrip().startswith("{"):
        d = json.loads(text)
        if d.get("format") == "hence-core-spec/1":
            return lower(d)
        return ir.from_json(d), []
    return ir.parse(text), []
