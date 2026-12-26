"""A first specification from the trees of `walk`.

It says what the code does, path by path: conditions in their order, changes, events, results. Words become exact numbers
where they fit or where the code has tested that they do. Everything else is written with `% 2^256`, so the draft never
hides that something can wrap. Lines with TODO are what the language or this program cannot say.
"""
from ..core.evm import topic
from . import families, term
from .files import reason
from .memory import Memory, word
from .term import WORD, mask, op, signed
from .walk import Block

ONE = ("callvalue",)


class Unsaid(Exception):
    """The language or this program has no words for it."""


def plain(n):
    """A number as people write it."""
    if n >= 1 << 16:
        k = n.bit_length()
        if n == 1 << k-1:
            return f"2^{k-1}"
        if n == mask(k):
            return f"(2^{k} - 1)"
        z = len(str(n)) - len(str(n).rstrip("0"))
        if z >= 6:
            return f"10^{z}" if n == 10**z else f"{n//10**z} * 10^{z}"
    return str(n)


def kind(type):
    return "address" if type.startswith(("address", "contract ", "Interface")) or type in ("payable",) else "number" if type.startswith("enum ") else "bool" if type == "bool" else \
        "bytes" if type.startswith("bytes") else "text" if type in ("string", "bytes") or type.startswith("String") else "number"


def width(type):
    if kind(type) in ("address", "bool"):
        return {"address": 160, "bool": 1}[kind(type)]
    digits = type[4:] if type.startswith("uint") else ""
    return int(digits) if digits.isdigit() else 256


def bitfield(x, shift, n, width=term.bits):
    """The bits of X from SHIFT on, N of them. WIDTH says how many bits a word has."""
    if isinstance(x, int):
        return x >> shift & mask(n)
    if width(x) <= shift:
        return 0
    if x[0] == "and" and isinstance(x[1], int) and (x[1] & mask(width(x[2]))) >> shift & mask(n) == 0:
        return 0
    if x[0] == "or":
        return op("or", bitfield(x[1], shift, n, width), bitfield(x[2], shift, n, width))
    if shift == 0 and width(x) <= n:
        while x[0] == "and" and isinstance(x[1], int) and (k := term.low(x[1])) and width(x[2]) <= k:
            x = x[2]
        return x
    if x[0] == "or":
        return op("or", bitfield(x[1], shift, n, width), bitfield(x[2], shift, n, width))
    if x[0] == "and" and isinstance(x[1], int):
        m = x[1] >> shift & mask(n)
        return 0 if m == 0 else bitfield(x[2], shift, n, width) if m == mask(n) else op("and", m, bitfield(x[2], shift, n, width))
    if x[0] == "shr" and isinstance(x[1], int):
        return bitfield(x[2], shift+x[1], n, width) if shift+x[1] < 256 else 0
    if x[0] == "shl" and isinstance(x[1], int) or x[0] == "sum" and x[1] == 0 and len(x[2]) == 1 and x[2][0][1] & (x[2][0][1]-1) == 0:
        k, y = (x[1], x[2]) if x[0] == "shl" else (x[2][0][1].bit_length()-1, x[2][0][0])
        if shift >= k:
            return bitfield(y, shift-k, n, width)
        if shift+n <= k:
            return 0
    return op("and", mask(n), op("shr", shift, x))


def at(x, size):
    """The word X for this number of bytes in the calldata, or None if it depends on something else."""
    if isinstance(x, int):
        return x
    if x == ("calldatasize",):
        return size
    if x[0] == "sum":
        parts = [(at(t, size), k) for t, k in x[2]]
        return None if any(v is None for v, _ in parts) else (x[1] + sum(v*k for v, k in parts)) % WORD
    if x[0] in ("load", "tload", "phi", "calldataload", "replyword", "unknown", "hashbytes", "ok", "created") or len(x) == 1:
        return None
    parts = [at(y, size) for y in x[1:]]
    return None if None in parts else op(x[0], *parts)


def always(c, truth, least=4):
    """Whether C is TRUTH for every number of bytes that a transaction can have. It looks at some numbers only."""
    found = {at(c, n) for n in (least, least+1, least+31, least+32, 1000, 49152, 2**20, 2**24)}
    return None not in found and all(bool(v) == truth for v in found)


class Path:
    """What is known on the way to a statement."""
    def __init__(self, draft, inputs):
        self.draft, self.inputs = draft, inputs     # the head of the arguments: byte -> (name, type)
        self.loads, self.stores, self.exact, self.lines = {}, [], set(), []
        self.positive, self.small = set(), {}       # what is not zero, and how many bits a word has at most

    def copy(self):
        p = Path(self.draft, self.inputs)
        p.loads, p.stores, p.exact, p.positive, p.small = dict(self.loads), list(self.stores), set(self.exact), set(self.positive), dict(self.small)
        return p

    # Types

    def type(self, x):
        if isinstance(x, int):
            return "number"
        if x[0] in ("caller", "self", "origin", "coinbase"):
            return "address"
        if x[0] in term.TRUTH:
            return "bool"
        if x[0] == "calldataload" and x[1] in self.inputs:
            return kind(self.inputs[x[1]][1])
        if x[0] == "fixed" and x[1] in self.draft.fixed:
            return kind(self.draft.fixed[x[1]]["type"])
        if x[0] == "load":
            t = self.tables(x[2])[0]
            return kind(t[0]["type"]) if len(t) == 1 else "number"
        if x[0] == "and" and isinstance(x[1], int):
            if (f := self.part(x)):
                return kind(f[0]["type"])
            return self.type(x[2]) if (n := term.low(x[1])) and n in (1, 8, 160) else "number"
        if x[0] in ("and", "or") and all(self.type(y) == "bool" for y in x[1:]):
            return "bool"
        if x[0] == "shr" and (f := self.part(x)):
            return kind(f[0]["type"])
        return "number"

    def width(self, x):
        """X needs no more bits than this."""
        n = term.bits(x)
        if isinstance(x, tuple):
            if x[0] == "calldataload" and x[1] in self.inputs:
                n = min(n, width(self.inputs[x[1]][1]))
            elif x[0] == "fixed" and x[1] in self.draft.fixed:
                n = min(n, width(self.draft.fixed[x[1]]["type"]))
            elif x[0] == "load" and len(t := self.tables(x[2])[0]) == 1:
                n = min(n, width(t[0]["type"]))
            elif f := self.part(x):
                n = min(n, f[0]["bits"])
            elif x[0] == "and" and isinstance(x[1], int):
                n = min(n, self.width(x[2]))
            n = min(n, self.small.get(x, 256))
        return n

    # Storage

    def tables(self, slot):
        found, keys = families.match(self.draft.tables, slot, self.draft.way)
        if not found:
            raise Unsaid(f"no table has the slot {term.show(slot)}")
        return found, keys

    def name(self, t, keys):
        base, _, last = t["name"].partition(".")
        base = safe(base)
        args = ", ".join(self.say(k, kind(y)) for k, y in zip(keys, t["keys"]))
        return base + (f"({args})" if keys else "") + (f"{'.' if keys else '_'}{last.replace('.', '_')}" if last else "")

    def part(self, x):
        """The field that a mask or a shift takes out of a packed word, and the word."""
        shift, y, n = 0, x, 256
        if y[0] == "and" and isinstance(y[1], int):
            n, y = term.low(y[1]), y[2]
            if n is None:
                return None
        if isinstance(y, tuple) and y[0] == "shr" and isinstance(y[1], int):
            shift, y = y[1], y[2]
        if not isinstance(y, tuple) or y[0] != "load":
            return None
        found, _ = self.tables(y[2])
        n = min(n, 256-shift)
        for t in found:
            if t["shift"] == shift and (t["bits"] == n or t["bits"] <= n and max(u["shift"]+u["bits"] for u in found) <= shift+n
                                        and not any(u["shift"] > shift for u in found)) and (len(found) > 1 or n < 256):
                return t, y
        # bool fields are read with a mask of one byte
        return None

    def read(self, x, t=None):
        """The word or field that a load has read. Expressions speak about the state before the call, so what was written
        before the load on this path is put in where the keys could be equal."""
        found, keys = self.tables(x[2])
        if t is None:
            if len(found) > 1:
                raise Unsaid("a packed word is used as a whole")
            t = found[0]
        out = self.name(t, keys)
        if x[2] in self.loads.get(x, {}):
            raise Unsaid("a slot was written before")
        for slot, value in self.loads.get(x, {}).items():
            other, theirs = self.tables(slot)
            if any(u is t for u in other):
                same = " && ".join(f"{self.say(a, kind(y))} == {self.say(b, kind(y))}" for a, b, y in zip(keys, theirs, t["keys"]))
                out = f"(if {same or 'true'} then {self.say(bitfield(value, t['shift'], t['bits'], self.width), kind(t['type']))} else {out})"
        return out

    # Numbers

    def say(self, x, want="number"):
        """X as an expression of the kind WANT."""
        text = self.value(x)
        have = self.type(x)
        if isinstance(x, int):
            if want == "address":
                return "zero" if x == 0 else f"0x{x:040x}"
            if want == "bool":
                return "true" if x else "false"
            if want == "bytes":
                return f"0x{x:064x}" if x else 'bytes32("")'
            return plain(x)
        if have == "bool" and want == "number":
            return f"(if {text} then 1 else 0)"
        if want == "bool" and have != "bool":
            return f"({text} != 0)"
        return text

    def sum(self, x):
        """A sum as an exact number, or None if it can leave the words."""
        c, parts = signed(x[1]), [(t, signed(k)) for t, k in x[2]]
        plus = [(t, k) for t, k in parts if k > 0]
        minus = [(t, -k) for t, k in parts if k < 0]
        fits = c*(c > 0) + sum(k*mask(self.width(t)) for t, k in plus) < WORD
        if not (x in self.exact or fits and not minus and c >= 0):
            return None

        def times(t, k):
            return self.say(t) if k == 1 else f"{plain(k)} * {self.say(t)}"
        up = [times(t, k) for t, k in plus] + ([plain(c)] if c > 0 else [])
        down = [times(t, k) for t, k in minus] + ([plain(-c)] if c < 0 else [])
        return "(" + " - ".join([" + ".join(up) or "0", *down]) + ")"

    def value(self, x):
        if isinstance(x, int):
            return plain(x)
        k = x[0]
        if (f := self.part(x)) and k in ("and", "shr"):
            return self.read(f[1], f[0])
        match k:
            case "caller" | "self":
                return k
            case "callvalue":
                return "paid"
            case "timestamp":
                return "now"
            case "fixed" if x[1] in self.draft.fixed:
                return safe(self.draft.fixed[x[1]]["name"])
            case "calldataload":
                if x[1] not in self.inputs:
                    raise Unsaid(f"calldata at {term.show(x[1])}")
                return self.inputs[x[1]][0]
            case "load":
                return self.read(x)
            case "sum":
                if (s := self.sum(x)) is not None:
                    return s
                parts = [("" if signed(n) > 0 else "-", self.say(t), abs(signed(n))) for t, n in x[2]]
                up = [f"{s}" if n == 1 else f"{plain(n)} * {s}" for g, s, n in parts if not g] + ([plain(signed(x[1]))] if signed(x[1]) > 0 else [])
                down = [f"{s}" if n == 1 else f"{plain(n)} * {s}" for g, s, n in parts if g] + ([plain(-signed(x[1]))] if signed(x[1]) < 0 else [])
                if len(down) > 1 or any("*" in d for d in down):
                    raise Unsaid(f"the word {term.show(x)}")
                return "((" + " - ".join([" + ".join([*(["2^256"] if down else []), *up]), *down]) + ") % 2^256)"
            case "mul":
                text = f"{self.say(x[1])} * {self.say(x[2])}"
                return f"({text})" if x in self.exact or self.width(x[1])+self.width(x[2]) <= 256 else f"({text} % 2^256)"
            case "div" | "mod":
                a, b = self.say(x[1]), self.say(x[2])
                text = f"{a} {'/' if k == 'div' else '%'} {b}"
                return f"({text})" if isinstance(x[2], int) and x[2] or x[2] in self.positive else f"(if {b} == 0 then 0 else {text})"
            case "shr" if isinstance(x[1], int):
                return f"({self.say(x[2])} / 2^{x[1]})"
            case "shl" if isinstance(x[1], int):
                return f"({self.say(x[2])} * 2^{x[1]}" + (")" if self.width(x[2])+x[1] <= 256 else " % 2^256)")
            case "and" if (n := term.low(x[1])) is not None:
                return self.say(x[2], self.type(x[2])) if self.width(x[2]) <= n else f"({self.say(x[2])} % 2^{n})"
        if self.type(x) == "bool":
            return self.test(x)
        raise Unsaid(f"the word {term.show(x)}")

    # Conditions

    def test(self, c, truth=True):
        """The condition C, or its opposite."""
        if isinstance(c, int):
            return "true" if bool(c) == truth else "false"
        k = c[0]
        if k == "iszero":
            return self.test(c[1], not truth)
        if k == "or" and self.type(c) == "bool" or k == "and" and self.type(c) == "bool" and not isinstance(c[1], int):
            word_ = "||" if (k == "or") == truth else "&&"
            if (m := self.product(c)) is not None:
                _, a, b, fits = m
                return f"{self.say(a)} * {self.say(b)} {'<' if truth == fits else '>='} 2^256"
            return f"({self.test(c[1], truth)} {word_} {self.test(c[2], truth)})"
        if k == "slt":
            low = [self.width(y) < 256 for y in c[1:]]
            if all(low):
                return self.test(op("lt", *c[1:]), truth)
            a, b = self.say(c[1]), self.say(c[2])       # a word from 2^255 on is negative
            half = [f"{y} >= 2^255" for y in (a, b)]
            less = f"(if {half[0]} then ({b} < 2^255 || {a} < {b}) else ({b} < 2^255 && {a} < {b}))"
            return less if truth else f"!{less}"
        if k == "lt":
            if (w := self.wraps(c)) is not None:
                up, a, b = w
                return f"{self.say(a)} {'+' if up else '<'} {self.say(b)}" + (f" {'>=' if truth else '<'} 2^256" if up else "") if up or truth else \
                    f"{self.say(a)} >= {self.say(b)}"
            if (d := self.below(c)) is not None:
                return f"{self.say(d[0])} {'>=' if truth else '<'} {self.say(d[1])}"
            return f"{self.say(c[1])} {'<' if truth else '>='} {self.say(c[2])}"
        if k == "eq":
            have = next((self.type(y) for y in c[1:] if isinstance(y, tuple)), "number")
            if isinstance(c[1], int) and have == "bool":
                return self.test(c[2], truth == bool(c[1]))
            a, b = (c[2], c[1]) if isinstance(c[1], int) else c[1:]
            return f"{self.say(a, have)} {'==' if truth else '!='} {self.say(b, have)}"
        have = self.type(c)
        if have == "bool":
            text = self.value(c)
            return text if truth else f"!{text}"
        return f"{self.say(c, have)} {'!=' if truth else '=='} {self.say(0, have)}"

    @staticmethod
    def wraps(c):
        """The test of an addition or a subtraction for leaving the words: (True, a, b) for a + b, (False, a, b) for a - b.
        For all words, y + d is less than y after the cut if and only if y + d leaves the words, and x - d is greater than x if
        and only if d is greater than x. So only the shape decides which of both people want to read."""
        _, x, y = c
        d = op("sub", x, y)

        def up(z):
            return signed(z) > 0 if isinstance(z, int) else z[0] != "sum" or signed(z[1]) >= 0 and all(signed(k) > 0 for _, k in z[2])

        def long(z):
            return 1 if isinstance(z, int) or z[0] != "sum" else len(z[2]) + (z[1] != 0)
        if isinstance(x, int) or isinstance(y, int) or not up(d) or long(d) >= max(long(x), long(y)):
            return None
        return (True, y, d) if long(y) < long(x) else (False, x, d) if long(x) < long(y) else None

    def tidy(self, c):
        """The test of a small type before an addition: 2^n - 1 - b < a says that a + b needs more than n bits. The answer is the
        condition and whether it is the opposite of C."""
        if c[0] == "lt" and isinstance(c[1], tuple) and c[1][0] == "sum" and len(c[1][2]) == 1 and (n := term.low(c[1][1])) and n < 256:
            b, k = c[1][2][0]
            if signed(k) == -1 and self.width(b) <= n and self.width(c[2]) <= n:
                return op("lt", op("add", c[2], b), 1 << n), True
        return c, False

    def below(self, c):
        """`(a - b) mod 2^256 < 2^n` with a < 2^n and b < 2^256 - 2^n + 1 says b <= a: this is how small types test a difference. Returns a and b."""
        if not (isinstance(c[2], int) and (n := term.low(c[2]-1)) and isinstance(c[1], tuple) and c[1][0] == "sum" and n < 255):
            return None
        const, parts = signed(c[1][1]), c[1][2]
        up = term.total(const if const > 0 else 0, {t: k for t, k in parts if signed(k) > 0})
        down = term.total(-const if const < 0 else 0, {t: -signed(k) for t, k in parts if signed(k) < 0})
        if down == 0 or self.width(up) > n or self.width(down) > n or isinstance(up, tuple) and up[0] == "sum" or isinstance(down, tuple) and down[0] == "sum":
            return None
        return up, down

    def decided(self, c, truth):
        """Whether the path already says that C is TRUTH."""
        if c[0] == "lt" and not truth:
            w = self.wraps(c)
            return op("sub", c[1], c[2]) in self.exact or w is not None and op("add" if w[0] else "sub", *w[1:]) in self.exact
        return False

    @staticmethod
    def product(c):
        """`a == 0 || a * b / a == b` tests a product, and `a != 0 && b > (2^256 - 1) / a` tests the opposite."""
        if c[0] == "and":
            for zero, big in (c[1:], c[:0:-1]):
                a = zero[1][1] if isinstance(zero, tuple) and zero[0] == "iszero" and zero[1][0] == "iszero" else zero
                if isinstance(big, tuple) and big[0] == "lt" and big[1] == op("div", term.MAX, a):
                    return op("mul", a, big[2]), a, big[2], False
        if c[0] != "or":
            return None
        for zero, same in (c[1:], c[:0:-1]):
            if zero[0] == "iszero" and same[0] == "eq":
                a = zero[1]
                for q, b in (same[1:], same[:0:-1]):
                    if isinstance(q, tuple) and q[0] == "div" and q[2] == a and q[1] == op("mul", a, b):
                        return q[1], a, b, True
        return None

    def learn(self, c, truth):
        if c[0] == "slt" and all(self.width(y) < 256 for y in c[1:]):
            c = op("lt", *c[1:])
            if isinstance(c, int):
                return
            if c[0] == "iszero":
                c, truth = c[1], not truth
        if c[0] == "lt" and not truth:
            if (w := self.wraps(c)):
                up, a, b = w
                self.exact.add(op("add" if up else "sub", a, b))
            else:
                self.exact.add(op("sub", c[1], c[2]))
        if c[0] == "lt" and truth:
            self.exact.add(op("sub", c[2], c[1]))
            self.positive.add(c[2])
            if self.below(c):
                self.exact.add(c[1])
            if isinstance(c[2], int) and (n := term.low(c[2]-1)):
                self.small[c[1]] = min(n, self.small.get(c[1], 256))
        if (m := self.product(c)) and truth == m[3]:
            self.exact.add(m[0])
        if c[0] not in term.TRUTH and truth:
            self.positive.add(c)
        if c[0] == "eq" and c[1] == 0 and not truth:
            self.positive.add(c[2])


def safe(name):
    """NAME, or with _ behind it if the language keeps the word for itself."""
    return name + "_"*(name in RESERVED)


class Draft:
    def __init__(self, build, tables, way, lifted=None):
        self.build, self.tables, self.way = build, tables, way
        self.fixed = {x["key"]: x for x in (lifted or {}).get("fixed", ())}
        self.size = (lifted or {}).get("runtime", {}).get("size", 0)
        self.events = {topic(f"{e['name']}({','.join(i['type'] for i in e['inputs'])})"): e for e in build.get("abi", []) if e.get("type") == "event"}
        self.errors = {}
        for e in build.get("abi", []):
            if e.get("type") == "error":
                signature = f"{e['name']}({','.join(i['type'] for i in e['inputs'])})"
                self.errors["0x"+topic(signature).to_bytes(32, "big")[:4].hex()] = e
        self.panics, self.building = False, False

    def implied(self, c, truth, p):
        """The signature of a method already says it: enough calldata, arguments of their types, no ether."""
        if always(c, truth, 4 + 32*len(p.inputs)):
            return True
        if c == ONE and not truth or c[0] == "lt" and c[1] == ("calldatasize",) and not truth:
            return True
        if c[0] == "or" and not truth:
            return all(self.implied(x, False, p) if x[0] != "iszero" else self.implied(x[1], True, p) for x in c[1:])
        if c[0] == "eq" and truth:
            return any(x[0] == "and" and x[2] == y and (n := term.low(x[1])) and y[0] == "calldataload" and y[1] in p.inputs and width(p.inputs[y[1]][1]) == n
                       for x, y in (c[1:], c[:0:-1]) if isinstance(x, tuple) and isinstance(y, tuple))
        if truth and c[0] == "lt" and isinstance(c[2], int) and c[1][0] == "calldataload" and c[1][1] in p.inputs:
            return 1 << width(p.inputs[c[1][1]][1]) == c[2]
        return False

    def otherwise(self, pieces, p):
        """The reason behind `else`."""
        why = reason(pieces)
        if why == "empty":
            return ""
        if isinstance(why, dict) and "panic" in why:
            self.panics = True
            return f" else Panic({why['panic']})"
        if isinstance(why, dict) and "text" in why:
            return f' else "{why["text"]}"'
        if isinstance(why, dict) and why.get("error") in self.errors:
            e = self.errors[why["error"]]
            args = self.words(pieces, 4, len(e["inputs"]))
            return f" else {e['name']}({', '.join(p.say(a, kind(i['type'])) for a, i in zip(args, e['inputs']))})"
        return f"  // TODO the reason is {why}"

    @staticmethod
    def words(pieces, skip, n):
        m = Memory()
        m.write(0, pieces)
        return [word(m.read(skip+32*i, 32)) for i in range(n)]

    def method(self, m, tree):
        inputs, names = self.arguments(m)
        p = Path(self, inputs)
        self.outputs = [x for o in m["outputs"] for x in self.flat(o)]
        view = "view " if m.get("stateMutability") in ("view", "pure") else "payable " if m.get("stateMutability") == "payable" else ""
        outs = [self.typed(o["type"]) for o in self.outputs]
        head = f"  external {view}{m['name']}({', '.join(names)})" + (f": {outs[0]}" if len(outs) == 1 else f": ({', '.join(outs)})" if outs else "")
        return [f"{head} {{", *self.block(tree, p, "    "), "  }"]

    def constructor(self, tree):
        m = next((m for m in self.build.get("abi", []) if m.get("type") == "constructor"), {"inputs": []})
        inputs, names = self.arguments(m)
        self.outputs, self.building = [], True
        body = self.block(tree, Path(self, inputs), "    ")
        self.building = False
        payable = "payable " if m.get("stateMutability") == "payable" else ""
        return [f"  {payable}constructor({', '.join(names)}) {{", *body, "  }"] if body else [f"  {payable}constructor({', '.join(names)}) {{}}"]

    @staticmethod
    def flat(o):
        """A struct of values without tails travels as its members."""
        if o["type"] == "tuple":
            return [y for x in o["components"] for y in Draft.flat(x)]
        base, _, n = o["type"].rstrip("]").rpartition("[")
        return Draft.flat({**o, "type": base})*int(n) if n.isdigit() and int(n) <= 16 and base and base != "String" and base != "Bytes" else [o]

    def arguments(self, m):
        inputs, at, names = {}, 4, []
        for i, x in enumerate(m["inputs"]):
            name = (x["name"] or f"a{i}").lstrip("_") or f"a{i}"
            if name in RESERVED or name in {t["name"].partition(".")[0] for t in self.tables}:
                name += "_"
            names.append(f"{name}: {self.typed(x['type'])}")
            inputs[at] = name, x["type"]
            at += 32
        return inputs, names

    @staticmethod
    def typed(type):
        if type in ("string", "bytes"):
            return "String[256]"
        return "address" if type.startswith("contract ") else "uint8" if type.startswith("enum ") else type

    def block(self, b, p, pad):
        """The statements from here to the end of the call."""
        out = []
        while True:
            try:
                self.steps(b, p, pad, out)
                e = b.end
                if e[0] != "if":
                    return out + self.leave(e, p, pad)
                c, yes, no = e[1:4]
                c, other = p.tidy(c)
                if other:
                    yes, no = no, yes
                for bad, good, truth in ((no, yes, True), (yes, no, False)):
                    if not bad.steps and bad.end[0] == "revert":
                        if not (p.decided(c, truth) or always(c, truth, 4 + 32*len(p.inputs)) or reason(bad.end[1]) == "empty" and self.implied(c, truth, p)):
                            out.append(f"{pad}require {p.test(c, truth)}{self.otherwise(bad.end[1], p)}")
                        p.learn(c, truth)
                        b = good
                        break
                else:
                    q, r = p.copy(), p.copy()
                    text = p.test(c)
                    q.learn(c, True)
                    r.learn(c, False)
                    left, right = self.block(yes, q, pad+"  "), self.block(no, r, pad+"  ")
                    out.append(f"{pad}if {text} {{")
                    out += left
                    if right:
                        out += [f"{pad}}} else {{", *right]
                    return [*out, f"{pad}}}"]
            except Unsaid as x:
                return [*out, f"{pad}// TODO pc {b.last}: {x}"]

    def steps(self, b, p, pad, out):
        for x in b.steps:
            if x[0] == "read" and x[2][0] == "load":
                before = {}
                for slot, value in p.stores:
                    before[slot] = value
                p.loads[x[2]] = before
            elif x[0] == "store":
                p.stores.append((x[2], x[3]))
            elif x[0] == "log":
                topics, pieces = x[2:]
                e = self.events.get(topics[0]) if topics and isinstance(topics[0], int) else None
                if e is None:
                    out.append(f"{pad}// TODO pc {x[1]}: an event that the ABI does not name")
                    continue
                rest, plainly = list(topics[1:]), [i for i in e["inputs"] if not i["indexed"]]
                data = self.words(pieces, 0, len(plainly))
                args = [p.say(rest.pop(0) if i["indexed"] else data.pop(0), kind(i["type"])) for i in e["inputs"]]
                out.append(f"{pad}emit {e['name']}({', '.join(args)})")
            else:
                out.append(f"{pad}// TODO pc {x[1]}: {x[2][0] if isinstance(x[2], tuple) else x[0]}")

    def leave(self, e, p, pad):
        if e[0] == "revert":
            return [f"{pad}require false{self.otherwise(e[1], p)}"]
        if e[0] not in ("return", "stop"):
            return [f"{pad}// TODO this way ends with {e[0]}"]
        out, last = [], {}
        for slot, value in p.stores:
            last[slot] = value
        for slot, value in last.items():
            found, keys = p.tables(slot)
            for t in found:
                out += self.update(p, t, keys, slot, value, pad)
        if e[0] == "return" and self.building:      # the code that the constructor hands over, with its values
            code = Memory()
            code.write(0, e[1])
            for x in self.fixed.values():
                v = word(code.read(x["places"][0][0] if x["places"] else self.size+x["behind"], 32))
                out.append(f"{pad}{safe(x['name'])} = {p.say(v, kind(x['type']))}")
        if e[0] == "return" and self.outputs:
            outs = self.outputs
            if len(outs) == 1 and outs[0]["type"] in ("string", "bytes"):
                data = b"".join(x for x in e[1] if isinstance(x, bytes))
                if sum(len(x) if isinstance(x, bytes) else 0 for x in e[1]) < 64 or not all(isinstance(x, bytes) for x in e[1]):
                    raise Unsaid("a text that is no constant")
                n = int.from_bytes(data[32:64], "big")
                return [*out, f'{pad}return "{data[64:64+n].decode()}"']
            values = [p.say(v, kind(o["type"])) for v, o in zip(self.words(e[1], 0, len(outs)), outs)]
            out.append(f"{pad}return " + (values[0] if len(values) == 1 else f"({', '.join(values)})"))
        return out

    def update(self, p, t, keys, slot, value, pad):
        """The change of one field: a credit or debit where the code adds to what it has read, otherwise a new value."""
        name = p.name(t, keys)
        new = bitfield(value, t["shift"], t["bits"], p.width)
        for x in p.loads:
            if x[2] != slot:
                continue
            old = bitfield(x, t["shift"], t["bits"], p.width)
            if new == old:
                return []
            d = op("sub", new, old)
            if kind(t["type"]) != "number" or isinstance(d, tuple) and old in term.linear(d)[1]:
                continue
            c, parts = term.linear(d)
            if any(isinstance(y, tuple) and x in term.linear(y)[1] for y in parts):
                continue
            up = term.total(c if signed(c) > 0 else 0, {y: k for y, k in parts.items() if signed(k) > 0})
            down = term.total(-signed(c) if signed(c) < 0 else 0, {y: -signed(k) for y, k in parts.items() if signed(k) < 0})
            return [f"{pad}{name} += {p.say(up)}"]*(up != 0) + [f"{pad}{name} -= {p.say(down)}"]*(down != 0)
        return [f"{pad}{name} = {p.say(new, kind(t['type']))}"]


RESERVED = set("let require if then else return emit send call create each in where external view payable constructor transition function curve state "
               "entity relation endpoint interface enum const event error invariant receive contract abi during true false zero self msg block caller now paid "
               "sum product nondecreasing".split())


def draft(build, trees, tables, way, constructor=None, lifted=None):
    """LIFTED is what lift.json has. It names the values that the constructor puts into the code."""
    d = Draft(build, tables, way, lifted)
    abi = {f"{m['name']}({','.join(i['type'] for i in m['inputs'])})": m for m in build.get("abi", []) if m.get("type") == "function"}
    bodies = []
    for signature, tree in trees.items():
        m = abi.get(signature)
        bodies += ["", *(d.method(m, tree) if m else [f"  // TODO the method {signature} is not in the ABI"])]
    out = [f"contract {build.get('contract') or 'Lifted'} {{"]
    done = set()
    for t in tables:
        base, _, last = t["name"].partition(".")
        if (base, t["keys"]) in done:
            continue
        done.add((base, t["keys"]))
        fields = [x for x in tables if x["name"].partition(".")[0] == base and x["keys"] == t["keys"]]
        keys = ", ".join("address" if kind(k) == "address" else k for k in t["keys"])
        if not t["keys"]:
            out += [f"  state {safe(x['name']).replace('.', '_')}: {d.typed(x['type'])}" for x in fields]
        elif len(fields) == 1 and not last:
            out.append(f"  relation {safe(base)}({keys}): {d.typed(t['type'])}")
        else:
            out.append(f"  relation {safe(base)}({keys}) {{")
            out += [f"    {x['name'].partition('.')[2].replace('.', '_') or 'first'}: {d.typed(x['type'])}" for x in fields]
            out.append("  }")
    out += [f"  state {safe(x['name'])}: {d.typed(x['type'])}  // in the code, not in storage" for x in d.fixed.values()]
    for e in d.events.values():
        out.append(f"  event {e['name']}({', '.join(('indexed ' if i['indexed'] else '') + d.typed(i['type']) for i in e['inputs'])})")
    if d.panics:
        out.append("  error Panic(uint256)")
    for e in d.errors.values():
        out.append(f"  error {e['name']}({', '.join(d.typed(i['type']) for i in e['inputs'])})")
    first = d.constructor(constructor) if constructor else ["  constructor() {}"]
    if d.panics and "  error Panic(uint256)" not in out:
        out.append("  error Panic(uint256)")
    out += ["", *first, *bodies, "}"]
    return "\n".join(out) + "\n"
