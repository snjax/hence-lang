"""A first specification from the trees of `walk`.

It says what the code does, path by path: conditions in their order, changes, events, results. Words become exact numbers
where they fit or where the code has tested that they do. Everything else is written with `% 2^256`, so the draft never
hides that something can wrap. Lines with TODO are what the language or this program cannot say.
"""
import itertools
import math
import re

from ..core.evm import hash_words, selector, topic
from . import ends, families, meet, term, texts, wide
from .files import fails, paid, reason
from .loops import EXACT
from .memory import Memory, word
from .term import MAX, WORD, mask, op, signed
from .walk import PLAIN, Block, Lost, nodes, related

ONE = ("callvalue",)
LOOKS = "extcodesize", "extcodehash"        # whether a contract is there
NOTHING = 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470        # the hash of an account without code


class Unsaid(Exception):
    """The language or this program has no words for it."""


def constant(head, words, apart):
    """The text that these words of the storage hold, or None. Vyper keeps the length APART from the first bytes."""
    if not isinstance(head, int) or not all(isinstance(w, int) for w in words):
        return None
    data = b"".join(w.to_bytes(32, "big") for w in words)
    if not apart:
        data, head = (data, head >> 1) if head & 1 else (head.to_bytes(32, "big")[:31], (head & 255) >> 1)
    text = data[:head]
    return text.decode() if len(text) == head and text.isascii() and text.decode().isprintable() and not set(text) & set(b'"\\\\') else None


def passes(end):
    """Whether the method fails with the answer of another contract."""
    return end[0] == "revert" and bool(end[1]) and all(isinstance(x, tuple) and x[0] == "reply" for x in end[1])


def same(a, b):
    """Whether the code does the same from A on as from B on, apart from the memory and the gas that it uses."""
    def next_(x):
        steps = [y[:1]+y[2:] for y in x.steps if y != ("meet",)]      # without the pc
        while x.end[0] == "join":
            x = x.end[1]
            steps += [y[:1]+y[2:] for y in x.steps if y != ("meet",)]
        return steps, x.end
    todo, seen = [(a, b)], set()
    while todo:
        a, b = todo.pop()
        if a is b or (id(a), id(b)) in seen:
            continue
        seen.add((id(a), id(b)))
        (left, e), (right, f) = next_(a), next_(b)
        if left != right or len(e) != len(f) or any(x != y for x, y in zip(e, f) if not isinstance(x, Block)):
            return False
        todo += [(x, y) for x, y in zip(e, f) if isinstance(x, Block)]
    return True


def live_lines(lines):
    """Discard unreferenced snapshots after gates expand. Calls must still run even when their results are ignored."""
    out, branches, used = [], [], set()
    ident = r"\b(?:x\d+|answer\d+(?:_\d+)?)\b"
    for line in reversed(lines):
        text = line.lstrip()
        if text == "}":
            branches.append((used.copy(), set()))
        elif text == "} else {":
            # The two arms can introduce the same name independently.
            after, _ = branches.pop()
            branches.append((after, used))
            used = after.copy()
            if out[-1] == line.removesuffix(" else {"):
                continue
        elif text.startswith("if ") and text.endswith(" {"):
            _, right = branches.pop()
            used.update(right)
        elif text.startswith("let "):
            names, sep, rhs = text[4:].partition(" = ")
            if sep and re.fullmatch(r"x\d+", names) and names not in used:
                continue
            if sep and rhs.startswith("call "):
                keep = re.sub(ident, lambda m: m[0] if m[0] in used else "_", names)
                line = line.replace(f"let {names} = ", f"let {keep} = ", 1)
            used.difference_update(re.findall(ident, names))
            text = rhs
        used.update(re.findall(ident, text.partition("//")[0]))
        out.append(line)
    out.reverse()
    return out


def statements(lines, pad):
    """The lines as whole statements, each one a list."""
    out = []
    for x in lines:
        text = x if isinstance(x, str) else x[1]+"let"
        if text.startswith(pad) and text[len(pad):len(pad)+1] not in (" ", "}", "") or not out:
            out.append([])
        out[-1].append(x)
    return out


def bound(parts):
    """The names that these statements introduce."""
    return {n for part in parts for x in part for n in (x[0].values() if not isinstance(x, str) else
            (n for m in re.finditer(r"\blet \(?([\w, ]+)\)? =", x) for n in m[1].split(", ")))}


def choice(p, c, left, right, pad):
    """Two ways as an `if`. What both do at the end stands behind it, unless it needs a name that only one way introduces."""
    a, b = statements(left, pad+"  "), statements(right, pad+"  ")
    k = next((i for i in range(min(len(a), len(b))) if a[-1-i] != b[-1-i]), min(len(a), len(b)))
    while k:
        used = {n for part in a[len(a)-k:] for x in part if isinstance(x, str) for n in re.findall(r"\w+", x)}
        if not used & bound(a[:len(a)-k]+b[:len(b)-k]):
            break
        k -= 1
    left, right = ([x for part in parts[:len(parts)-k] for x in part] for parts in (a, b))
    out = [f"{pad}if {p.test(c, bool(left))} {{", *(left or right), *([f"{pad}}} else {{", *right] if left and right else []), f"{pad}}}"] if left or right else []
    return out + [x[2:] if isinstance(x, str) else (x[0], x[1][2:]) for part in a[len(a)-k:] for x in part]


def ahead(b):
    """The failure that this block only leads to, or the block itself."""
    x = b
    while x.end[0] == "join" and not x.steps:
        x = x.end[1]
    return x if x.end[0] in ("revert", "invalid") and not x.steps else b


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
        m = (x[1] & mask(width(x[2]))) >> shift & mask(n)
        return 0 if m == 0 else bitfield(x[2], shift, n, width) if m == mask(min(n, width(x[2])-shift)) else op("and", m, bitfield(x[2], shift, n, width))
    if x[0] == "shr" and isinstance(x[1], int):
        return bitfield(x[2], shift+x[1], n, width) if shift+x[1] < 256 else 0
    if x[0] == "shl" and isinstance(x[1], int) or x[0] == "sum" and x[1] == 0 and len(x[2]) == 1 and x[2][0][1] & (x[2][0][1]-1) == 0:
        k, y = (x[1], x[2]) if x[0] == "shl" else (x[2][0][1].bit_length()-1, x[2][0][0])
        if shift >= k:
            return bitfield(y, shift-k, n, width)
        if shift+n <= k:
            return 0
    return op("and", mask(n), op("shr", shift, x))


def sizes(x, known=()):
    """The lengths of calldata and replies in X and the words that are KNOWN, or None if X depends on something else too."""
    if isinstance(x, int):
        return frozenset()
    if x[0] in ("calldatasize", "replysize") or x in known:
        return frozenset([x])
    if x[0] == "sum":
        parts = [sizes(t, known) for t, _ in x[2]]
    elif x[0] not in PLAIN or len(x) == 1:
        return None
    else:
        parts = [sizes(y, known) for y in x[1:]]
    return None if None in parts else frozenset().union(*parts)


def at(x, given):
    """The word X for these lengths and words."""
    if isinstance(x, int):
        return x
    if x in given:
        return given[x]
    if x[0] == "sum":
        return (x[1] + sum(at(t, given)*k for t, k in x[2])) % WORD
    return op(x[0], *(at(y, given) for y in x[1:]))


def holds(c, given):
    """Whether the test C comes out true for these lengths and words, or None if something else decides."""
    if (about := sizes(c, given)) is not None and about <= given.keys():
        return at(c, given) != 0
    if c[0] == "iszero":
        return None if (x := holds(c[1], given)) is None else not x
    if c[0] in ("or", "and"):       # one part can be enough, and dispatchers join the test for the length with the one for ether
        return next((c[0] == "or" for x in c[1:] if holds(x, given) is (c[0] == "or")), None)
    return None


def homes(tree):
    """The slots that get a value which a choice has left: name -> slot. The choices inside of this value belong to the slot too."""
    steps = [x for b in nodes(tree) for x in b.steps]
    found, inner = {x[3]: x[2] for x in steps if x[0] == "store" and isinstance(x[3], tuple) and x[3][0] == "left"}, {}
    for x in steps:
        if x[0] == "let" and isinstance(x[2], tuple) and x[2][0] == "either":
            inner["left", x[1]] = [y for y in x[2][2:] if isinstance(y, tuple) and y[0] == "left"]
    todo = list(found)
    while todo:
        x = todo.pop()
        for y in inner.get(x, ()):
            if y not in found:
                found[y] = found[x]
                todo.append(y)
    return found


def refuses(b, given):
    """Whether every way from here on fails for these lengths and words."""
    while b.end[0] in ("if", "join"):
        if b.end[0] == "join":
            b = b.end[1]
            continue
        if (way := holds(b.end[1], given)) is None:
            return all(refuses(x, given) for x in b.end[2:4])
        b = b.end[2] if way else b.end[3]
    return b.end[0] in ("revert", "invalid")


def foreign(build):
    """The methods that other contracts can have, by their selectors."""
    known = {}
    for m in [*COMMON, *(m for x in build.get("interfaces", {}).values() for m in x), *build.get("abi", []), *build.get("declared", [])]:
        if m.get("type", "function") == "function":
            known.setdefault(f"{selector(families.spelt(m)):08x}", m)
    return known


def reading(build, trees, first=None):
    """What the code does with arguments that are not properly encoded, as the words behind `decodes` in a specification, and what
    does not fit into them. `short`: missing bytes count as zeros. `wide`: a value that does not fit its type is cut, also in the
    answers of other contracts. `wide answers`: only there.

    Nothing here knows a compiler. A method that fails for every calldata with one byte less than its types need asks for the
    length, and one that fails for an address with a bit too much asks for that. Methods that fail with proper input too say nothing."""
    size, plain = ("calldatasize",), re.compile(r"(uint|int|bytes)[0-9]+|address|bool")
    found = {"short": {}, "constructor": {}, "wide": {}, "answers": {}}
    cut = lambda kind: kind in ("address", "bool") or kind.startswith("uint") and width(kind) < 256
    def ask(what, who, tree, good, bad):
        if not refuses(tree, good):
            # The third answer: a test on the way sees a difference, but not every way has such a test.
            some = any(b.end[0] == "if" and (now := holds(b.end[1], bad)) is not None and now != holds(b.end[1], good) for b in nodes(tree))
            found[what].setdefault("partly" if some and not refuses(tree, bad) else not refuses(tree, bad), []).append(who)
    for m in build.get("abi", []):
        if m.get("type") not in ("function", "constructor") or not m.get("inputs") or not all(plain.fullmatch(i["type"]) for i in m["inputs"]):
            continue
        signature = families.spelt(m) if m["type"] == "function" else "constructor"
        if (tree := trees.get(signature) if m["type"] == "function" else first) is None:
            continue
        n = 4 + 32*len(m["inputs"])
        ask("short" if m["type"] == "function" else "constructor", signature, tree, {size: n}, {size: n-1})
        for k, i in enumerate(m["inputs"]):
            if cut(i["type"]):
                x = "calldataload", 4+32*k
                ask("wide", signature, tree, {size: n, x: 1}, {size: n, x: 2**width(i["type"])+1})
    known = foreign(build)
    for who, tree in [*trees.items(), *([("constructor", first)] if first else [])]:
        for b, x in ((b, x) for b in nodes(tree) for x in b.steps if x[0] == "call" and x[5]):
            m = known.get(x[5][0][:4].hex()) if isinstance(x[5][0], bytes) else None
            for k, o in enumerate(m["outputs"] if m else ()):
                if cut(o["type"]):
                    size_, word_, n = ("replysize", x[2][1]), ("replyword", x[2][1], 32*k), 32*len(m["outputs"])
                    ask("answers", who, b, {size_: n, word_: 1}, {size_: n, word_: 2**width(o["type"])+1})
    word = {what: True in x for what, x in found.items()}
    mixed = [f"{'cuts too large values' if what in ('wide', 'answers') else 'reads missing bytes as zeros'}: "
             + ", but ".join(f"{say}{', '.join(dict.fromkeys(x[k]))}" for k, say in ((True, ""), ("partly", "only on some ways: "), (False, "not ")) if k in x)
             for what, x in found.items() if len(x) > 1 or "partly" in x]
    if word["short"] and found["constructor"].keys() == {False}:
        mixed.append("reads missing bytes as zeros in calls, but not for the constructor")
    if word["wide"] and found["answers"].keys() == {False}:
        mixed.append("cuts too large arguments, but not the answers of other contracts")
    return " ".join(["short"]*word["short"] + ["short constructor"]*(word["constructor"] and not word["short"])
                    + ["wide"]*word["wide"] + ["wide answers"]*(word["answers"] and not word["wide"])), mixed


MOST = 2**24        # nobody can pay for a longer calldata or reply


class Gate(dict):
    """A place in front of a call that lets others in, or in front of the changes at the end: text -> name. What was read before and is
    used behind it gets a name here. An expression behind the call reads the state that the call has left, and behind a change of a field
    the language does not let anybody read it, since that would be the old value."""


def factor(x):
    """n and y with X = n * y for a sum with a difference in it, such as 10 * a - 10 * b."""
    if not isinstance(x, tuple) or x[0] != "sum" or all(signed(k) > 0 for _, k in x[2]) and signed(x[1]) >= 0:
        return None
    n = math.gcd(signed(x[1]), *(signed(k) for _, k in x[2]))
    return (n, term.total(signed(x[1])//n, {t: signed(k)//n for t, k in x[2]})) if n > 1 else None


def stored(e):
    """The term of the machine for a word or some bits of it, if the expression E of ends.py is one."""
    if not isinstance(e, tuple) or e[0] not in EXACT:
        return e if isinstance(e, tuple) else None
    if e[0] in ("%", "/") and isinstance(e[2], int) and e[2] and e[2] & (e[2]-1) == 0 and (x := stored(e[1])) is not None:
        return op("and", e[2]-1, x) if e[0] == "%" else op("shr", e[2].bit_length()-1, x)
    return None


class Path:
    """What is known on the way to a statement."""
    def __init__(self, draft, inputs):
        self.draft, self.inputs = draft, inputs     # the head of the arguments: byte -> (name, type)
        self.loads, self.stores, self.exact, self.lines = {}, [], set(), []
        self.sides = None   # where two ways have met: the condition, and what is known behind each of them
        self.old = {}       # what was read before a call that let others in -> the Gate of this call
        self.gate, self.touched = None, set()   # the Gate in front of the changes that are being written, and the fields of the lines so far
        self.said, self.kinds = {}, {}      # a word that a loop or a choice leaves -> its name, its type
        self.positive, self.zero, self.small = set(), set(), {}     # what is not zero, what is, and how many bits a word has at most
        self.sizes = {("calldatasize",): (draft.case.end if draft.case else 4 + 32*len(inputs), MOST)}      # lengths
        self.answers = {}       # the calls: number -> (names, types)
        self.calls = {}     # the lines of the calls: number -> (text, place)
        self.moved = False  # whether the storage can be another one than at the start, because of a change that a call has seen or made
        self.spent = False  # whether a call could have moved ether, a static one cannot
        self.aware = False  # whether a test has looked at the storage as the last call that let others in has left it

    def copy(self):
        p = Path(self.draft, self.inputs)
        p.sizes, p.answers, p.old, p.said, p.kinds = dict(self.sizes), dict(self.answers), dict(self.old), dict(self.said), dict(self.kinds)
        p.loads, p.stores, p.exact, p.positive, p.small = dict(self.loads), list(self.stores), set(self.exact), set(self.positive), dict(self.small)
        p.zero = set(self.zero)
        p.calls, p.moved, p.spent, p.aware = dict(self.calls), self.moved, self.spent, self.aware
        return p

    def merged(self, paths, place=None):
        """What is known where these ways out of this path come together at the block PLACE, or None if they have left different things
        behind. That is no hindrance for a slot that this block writes itself before it looks at it, as in meet.py."""
        first, p = paths[0], self.copy()
        for q in paths:
            if (q.old.keys() != self.old.keys() or any(q.old[x] is not self.old[x] for x in q.old)
                    or q.answers != self.answers or any(q.loads.get(x, v) != v for x, v in first.loads.items())):
                return None
            p.loads |= q.loads
            p.moved |= q.moved
            p.aware |= q.aware
        contents, anew = [dict(q.stores) for q in paths], set()
        for x in place.steps if place else ():
            if x[0] == "store":
                anew.add(x[2])
            elif x[0] == "call" or x[0] == "read" and x[2][0] == "load" and not x[3:] and any(related(x[2][2], s) for c in contents for s in c if s not in anew and any(d.get(s) != c[s] for d in contents)):
                break
        if any(c.get(s) != d.get(s) for c in contents for d in contents for s in {*c, *d} - anew):
            return None
        p.stores = [(s, v) for s, v in first.stores if s not in anew or all(c.get(s) == contents[0][s] for c in contents)]
        p.positive, p.zero = (set.intersection(*(getattr(q, k) for q in paths)) for k in ("positive", "zero"))
        p.exact = {x for x in set().union(*(q.exact for q in paths)) if all(x in q.exact or q.vanishes(x) for q in paths)}
        p.small = {x: max(q.small[x] for q in paths) for x in first.small if all(x in q.small for q in paths)}
        p.sizes = {x: (min(q.sizes[x][0] for q in paths), max(q.sizes[x][1] for q in paths)) for x in first.sizes if all(x in q.sizes for q in paths)}
        return p

    def possible(self, c):
        """The truth values of C for the lengths that are possible here, or None if C is about something else."""
        about = sizes(c)
        if not about or len(about) > 2:
            return None
        choices = []
        for x in sorted(about):
            lo, hi = self.sizes.get(x, (0, MOST))
            choices.append([hi, *(n for d in (0, 1, 31, 32, 33, 64, 1000, 49152, 2**20) if (n := lo+d) <= hi)])
        return {bool(at(c, dict(zip(sorted(about), ns)))) for ns in itertools.product(*choices)}

    # Types

    def type(self, x):
        if isinstance(x, int):
            return "number"
        if x in self.kinds:
            return self.kinds[x]
        if x[0] in ("caller", "self", "origin", "coinbase"):
            return "address"
        if x[0] in term.TRUTH:
            return "bool"
        if x[0] == "left":
            return self.kinds.get(x, "number")
        if x[0] == "calldataload" and x[1] in self.inputs:
            return kind(self.inputs[x[1]][1])
        if x[0] == "fixed" and x[1] in self.draft.fixed:
            return kind(self.draft.fixed[x[1]]["type"])
        if x[0] == "replyword" and (w := self.answer(x)):
            return kind(w[1])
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
            elif x[0] == "replyword" and (w := self.answer(x)):
                n = min(n, width(w[1]))
            elif x[0] == "fixed" and x[1] in self.draft.fixed:
                n = min(n, width(self.draft.fixed[x[1]]["type"]))
            elif x[0] == "load" and len(t := self.tables(x[2])[0]) == 1:
                n = min(n, width(t[0]["type"]))
            elif f := self.part(x):
                n = min(n, f[0]["bits"])
            elif x[0] == "and" and isinstance(x[1], int):
                n = min(n, self.width(x[2]))
            elif x[0] == "sum" and x in self.exact:     # no more than what is added
                n = min(n, (max(signed(x[1]), 0) + sum(signed(k)*mask(self.width(t)) for t, k in x[2] if signed(k) > 0)).bit_length())
            n = min(n, self.small.get(x, 256))
        return n

    def answer(self, x):
        """The name and the type of a word that a call has returned."""
        names = self.answers.get(x[1], ())
        return names[x[2]//32] if isinstance(x[2], int) and x[2] % 32 == 0 and x[2]//32 < len(names) else None

    # Storage

    def tables(self, slot):
        known = self.draft.matched      # a tree asks for the same few slots on every path
        if slot not in known:
            known[slot] = families.match(self.draft.tables, families.opened(slot, {}), self.draft.way)
        found, keys = known[slot]
        if not found:
            raise Unsaid(f"no table has the slot {term.show(slot)}")
        return found, keys

    def name(self, t, keys):
        base, _, last = t["name"].partition(".")
        base = safe(base)
        args = ", ".join(self.say(k, kind(y)) for k, y in zip(keys, t["keys"]))
        if last and self.draft.apart(t):
            return f"{self.draft.single(t['name'])}({args})"
        return base + (f"({args})" if keys else "") + (f"{'.' if keys else '_'}{member(last)}" if last else "")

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
        if t["type"] in ("string", "bytes") or t["type"].startswith(("String[", "Bytes[")):
            raise Unsaid(f"the length or the form of {t['name']}, and the language has no words for that")
        out = self.name(t, keys)
        for slot, value in self.loads.get(x, ()):
            other, theirs = self.tables(slot)
            if not any(u is t for u in other):
                continue
            new = self.say(bitfield(value, t["shift"], t["bits"], self.width), kind(t["type"]))
            if slot == x[2]:
                out = new
            elif (same := self.same(t, keys, theirs)):
                out = f"(if {same} then {new} else {out})"
        gate = self.old.get(x, self.gate if id(t) in self.touched else None)
        return out if gate is None else self.named(gate, out, t)

    def named(self, gate, text, t):
        """The name in front of the call for what this text says there."""
        if text not in gate:
            name = t["name"].replace(".", "_") + "_before"
            while any(name in g.values() for g in (*self.old.values(), gate)):
                name += "_"
            gate[text] = name
        return gate[text]

    def same(self, t, keys, theirs):
        """The condition that two entries of a table are one, or None if they never are."""
        if any(isinstance(a, int) and isinstance(b, int) and a != b for a, b in zip(keys, theirs)):
            return None
        return " && ".join(f"{self.say(a, kind(y))} == {self.say(b, kind(y))}" for a, b, y in zip(keys, theirs, t["keys"]) if a != b)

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
        up = sorted(times(t, k) for t, k in plus) + ([plain(c)] if c > 0 else [])
        down = sorted(times(t, k) for t, k in minus) + ([plain(-c)] if c < 0 else [])
        return "(" + " - ".join([" + ".join(up) or "0", *down]) + ")"

    def value(self, x):
        if isinstance(x, int):
            return plain(x)
        k = x[0]
        if (h := wide.high(x)) and h[2] == 1:
            return f"({self.say(h[0])} * {self.say(h[1])} / 2^256)"
        if (q := wide.quotient(x)):
            return "(({} * {}) / {})".format(*map(self.say, q))
        if (f := self.part(x)) and k in ("and", "shr"):
            return self.read(f[1], f[0])
        if k in ("and", "shr") and isinstance(x[1], int):       # some bits of a word that the code has put together itself
            y = bitfield(x[2], 0, n, self.width) if k == "and" and (n := term.low(x[1])) else bitfield(x[2], x[1], 256-x[1], self.width) if k == "shr" else x
            if y != x:
                return self.value(y)
        match k:
            case "caller" | "self":
                return k
            case "callvalue":
                return "paid"
            case "timestamp":
                return "now"
            case "selfbalance":
                return "self.balance"
            case "balance" if x[2] == ("self",):
                return "self.balance"
            case "replyword" if (w := self.answer(x)):
                return w[0]
            case "left" | "and" | "shr" if x in self.said:
                return self.said[x]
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
                if (f := factor(x)) is not None:
                    return f"({self.say(f[1])} * {plain(f[0])}" + (")" if x in self.exact else " % 2^256)")
                parts = [("" if signed(n) > 0 else "-", self.say(t), abs(signed(n))) for t, n in x[2]]
                up = [f"{s}" if n == 1 else f"{plain(n)} * {s}" for g, s, n in parts if not g] + ([plain(signed(x[1]))] if signed(x[1]) > 0 else [])
                down = [f"{s}" if n == 1 else f"{plain(n)} * {s}" for g, s, n in parts if g] + ([plain(-signed(x[1]))] if signed(x[1]) < 0 else [])
                most = sum(-signed(n) for _, n in x[2] if signed(n) < 0) + (signed(x[1]) < 0)
                if most > 9:
                    raise Unsaid(f"the word {term.show(x)}")
                more = ["2^256" if most == 1 else f"{most} * 2^256"] if down else []
                return "((" + " - ".join([" + ".join([*more, *up]), *down]) + ") % 2^256)"
            case "addmod" | "mulmod":
                a, b, m = (self.say(y) for y in x[1:])
                text = f"({a} {'+' if k == 'addmod' else '*'} {b}) % {m}"
                return f"({text})" if isinstance(x[3], int) and x[3] or x[3] in self.positive else f"(if {m} == 0 then 0 else {text})"
            case "exp" if isinstance(x[2], int) or isinstance(x[1], int):
                a, b = self.say(x[1]), self.say(x[2])
                return f"({a}^{b})" if x in self.exact else f"({a}^{b} % 2^256)"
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
            case "and" if isinstance(x[1], int) and x[1] & mask(self.width(x[2])) == mask(self.width(x[2])):
                return self.say(x[2], self.type(x[2]))
            case "and" if (n := term.low(x[1])) is not None:
                return self.say(x[2], self.type(x[2])) if self.width(x[2]) <= n else f"({self.say(x[2])} % 2^{n})"
        if self.type(x) == "bool":
            return self.test(x)
        raise Unsaid(f"the word {term.show(x)}")

    def number(self, e, name="z"):
        """An expression of ends.py, whose numbers have no limit. NAME is the one that a choice looks for."""
        if isinstance(e, int):
            return plain(e)
        if e == ends.Z:
            return name
        if e[0] in ("max", "min"):
            return f"{e[0]} ? {{ {self.number(e[1], name)} <= {self.number(e[2], name)} }}"
        if (x := stored(e)) is not None:
            return self.say(x)
        parts = [f"({self.number(x, name)})" if isinstance(x, tuple) and x[0] in EXACT and stored(x) is None and (x[0] != "*" or e[0] not in "+-") and (x[0] != "^" or e[0] == "^")
                 else self.number(x, name) for x in e[1:]]
        return "^".join(parts) if e[0] == "^" else f" {e[0]} ".join(parts)

    # Conditions

    def test(self, c, truth=True):
        """The condition C, or its opposite."""
        if isinstance(c, int):
            return "true" if bool(c) == truth else "false"
        k = c[0]
        if (f := self.fits(c)) is not None:
            return f"{self.say(f[0])} + {f[1]} {'<' if truth == f[2] else '>='} 2^256"
        if k == "iszero":
            return self.test(c[1], not truth)
        if k == "sum" and wide.high(c) is None and signed(c[1]) <= 0 and all(signed(n) < 0 for _, n in c[2]):
            return self.test(op("sub", 0, c), truth)
        if k == "or" and self.type(c) == "bool" or k == "and" and self.type(c) == "bool" and not isinstance(c[1], int):
            word_ = "||" if (k == "or") == truth else "&&"
            if (m := self.product(c)) is not None:
                _, a, b, fits = m
                return f"{self.say(a)} * {self.say(b)} {'<' if truth == fits else '>='} 2^256"
            return f"({self.test(c[1], truth)} {word_} {self.test(c[2], truth)})"
        if (h := wide.high(c)):
            return f"{self.say(h[0])} * {self.say(h[1])} {'>=' if truth else '<'} 2^256"
        if k == "lt" and (h := wide.high(c[1])) and h[2] == 1:      # the quotient by c[2] is a word
            return f"{self.say(h[0])} * {self.say(h[1])} {'<' if truth else '>='} 2^256 * {self.say(c[2])}"
        if k == "slt":
            low = [self.width(y) < 256 for y in c[1:]]
            if all(low):
                return self.test(op("lt", *c[1:]), truth)
            a, b = self.say(c[1]), self.say(c[2])       # a word from 2^255 on is negative
            half = [f"{y} >= 2^255" for y in (a, b)]
            less = f"(if {half[0]} then ({b} < 2^255 || {a} < {b}) else ({b} < 2^255 && {a} < {b}))"
            return less if truth else f"!{less}"
        if k in ("eq", "lt") and (m := self.product(c)) is not None:
            return f"{self.say(m[1])} * {self.say(m[2])} {'<' if truth == m[3] else '>='} 2^256"
        if k == "lt":
            w = self.wraps(c)
            if w is None and isinstance(x := c[1], tuple) and x[0] == "sum" and signed(x[1]) < 0 and any(signed(n) < 0 for _, n in x[2]):
                w = self.wraps(meet.forms(c)[-1])
            if w is not None:
                up, a, b = w
                return f"{self.say(a)} {'+' if up else '<'} {self.say(b)}" + (f" {'>=' if truth else '<'} 2^256" if up else "") if up or truth else \
                    f"{self.say(a)} >= {self.say(b)}"
            if (d := self.below(c)) is not None:
                return f"{self.say(d[0])} {'>=' if truth else '<'} {self.say(d[1])}" if d[1] != 1 else f"{self.say(d[0])} {'!=' if truth else '=='} 0"
            return f"{self.say(c[1])} {'<' if truth else '>='} {self.say(c[2])}"
        if k == "eq" and self.draft.case and all(isinstance(y, tuple) and y[0] in ("hash", "hashbytes") for y in c[1:]):
            a, b = (self.draft.quoted(self, self.draft.case.text(y[1] if y[0] == "hashbytes" else [("word", z, 0, 32) for z in y[1:]]), False) for y in c[1:])
            if a and b:
                a, b = sorted((a, b), key=lambda x: (x not in self.draft.case.places, x))
                return f"{a} {'==' if truth else '!='} {b}"
        if k == "eq":
            have = next((self.type(y) for y in c[1:] if isinstance(y, tuple)), "number")
            if isinstance(c[1], int) and have == "bool":
                return self.test(c[2], truth == bool(c[1]))
            a, b = (c[2], c[1]) if isinstance(c[1], int) else c[1:]
            for x, y in ((a, b), (b, a)):       # a == -b says that a + b is zero
                if have == "number" and isinstance(x, tuple) and x[0] == "sum" and signed(x[1]) <= 0 and all(signed(n) < 0 for _, n in x[2]):
                    a, b = op("sub", y, x), 0
                    break
            return f"{self.say(a, have)} {'==' if truth else '!='} {self.say(b, have)}"
        have = self.type(c)
        if have == "bool":
            text = self.value(c)
            return text if truth else f"!{text}"
        return f"{self.say(c, have)} {'!=' if truth else '=='} {self.say(0, have)}"

    def fits(self, c):
        """The tests of x + k for a small number k: (x, k, whether C says that the sum is a word). Compilers write it as x + k < k,
        x < 2^256 - k, x > 2^256 - 1 - k, x == 2^256 - 1 or x + 1 != 0. Only a sum that the code computes too is meant here, for
        somebody can also want to know whether an allowance has no end."""
        if c[0] == "iszero":
            return (f[0], f[1], not f[2]) if isinstance(c[1], tuple) and (f := self.fits(c[1])) is not None else None
        x, k, fits = None, 0, False
        if c[0] == "lt" and isinstance(c[2], int):
            x, k, fits = (op("sub", c[1], c[2]), c[2], False) if isinstance(c[1], tuple) and c[1][0] == "sum" and c[1][1] == c[2] else (c[1], WORD-c[2], True)
        elif c[0] == "lt" and isinstance(c[1], int):
            x, k = c[2], WORD-1-c[1]
        elif c[0] == "eq" and MAX in c[1:]:
            x, k = c[2] if c[1] == MAX else c[1], 1
        elif c[0] == "sum" and c[1] == 1:
            x, k, fits = op("sub", c, 1), 1, True
        if not isinstance(x, tuple) or not 0 < k < 2**32 or self.width(x) < 256 or op("add", x, k) not in self.draft.sums or x[0] == "sum" and not self.whole(x):
            return None
        return x, k, fits

    def wraps(self, c):
        """The test of an addition or a subtraction for leaving the words: (True, a, b) for a + b, (False, a, b) for a - b.
        For all words, y + d is less than y after the cut if and only if y + d leaves the words, and x - d is greater than x if
        and only if d is greater than x. So only the shape decides which of both people want to read."""
        _, x, y = c
        d = op("sub", x, y)

        def up(z):
            if z in self.exact:     # a difference that is known not to leave the words
                return True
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
        if c[0] == "lt" and isinstance(c[2], int) and c[2] & (c[2]-1) == 0 and c[2] > 1 and self.part(d := op("shr", c[2].bit_length()-1, c[1])):
            return d, True      # the upper fields of a packed word are zero
        if c[0] == "lt" and isinstance(c[1], tuple) and (n := term.low(c[2])) and 1 < n < 256 and self.width(c[1]) == n:   # the test before x + 1
            return op("lt", op("add", c[1], 1), 1 << n), False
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

    def whole(self, x):
        """Whether a word is the number that its term says, without a cut at 2^256."""
        if isinstance(x, int) or x in self.exact or x[0] not in ("sum", "mul", "exp", "shl"):
            return True
        parts = [(t, signed(k)) for t, k in x[2]] if x[0] == "sum" else []
        return bool(parts) and signed(x[1]) >= 0 and all(k > 0 for _, k in parts) and signed(x[1])+sum(k*mask(self.width(t)) for t, k in parts) < WORD

    def vanishes(self, x):
        """Whether a product has a factor that is zero here."""
        return isinstance(x, int) or x[0] == "mul" and any(y in self.zero for y in x[1:]) or (f := factor(x)) is not None and f[1] in self.zero

    def decided(self, c, truth):
        """Whether the path already says that C is TRUTH."""
        if c[0] == "eq" and not truth:
            d = op("sub", c[1], c[2])
            return d in self.positive or isinstance(d, tuple) and d[0] == "sum" and self.whole(d) and all(signed(k) > 0 for _, k in d[2]) \
                and signed(d[1]) >= 0 and any(t in self.positive for t, _ in d[2])      # nothing is cut off, and one part is not zero
        if (f := self.fits(c)) is not None and truth == f[2] and op("add", *f[:2]) in self.exact:
            return True
        if c[0] == "lt" and not truth:
            w = self.wraps(c)
            return op("sub", c[1], c[2]) in self.exact and self.whole(c[1]) and self.whole(c[2]) or w is not None and op("add" if w[0] else "sub", *w[1:]) in self.exact
        return False

    def product(self, c):
        """`a == 0 || a * b / a == b` tests a product, and `a != 0 && b > (2^256 - 1) / a` tests the opposite."""
        if c[0] == "and":
            for zero, big in (c[1:], c[:0:-1]):
                a = zero[1][1] if isinstance(zero, tuple) and zero[0] == "iszero" and zero[1][0] == "iszero" else zero
                if isinstance(big, tuple) and big[0] == "lt" and big[1] == op("div", term.MAX, a):
                    return op("mul", a, big[2]), a, big[2], False
        if c[0] == "eq":
            for q, b in (c[1:], c[:0:-1]):
                if isinstance(q, tuple) and q[0] == "div" and (q[2] in self.positive or isinstance(q[2], int) and q[2]) and q[1] == op("mul", q[2], b):
                    return q[1], q[2], b, True
        if c[0] == "lt" and isinstance(c[1], tuple) and c[1][0] == "div" and c[1][1] == MAX and (c[1][2] in self.positive or isinstance(c[1][2], int) and c[1][2]):
            return op("mul", c[1][2], c[2]), c[1][2], c[2], False
        if c[0] != "or":
            return None
        for zero, same in (c[1:], c[:0:-1]):
            if same[0] == "eq":
                for q, b in (same[1:], same[:0:-1]):
                    # The test of a factor for zero compares two words if the factor is their difference.
                    if isinstance(q, tuple) and q[0] == "div" and zero == op("iszero", a := q[2]) and q[1] == op("mul", a, b):
                        return q[1], a, b, True
        return None

    def late(self, x):
        """Whether X has something from the storage as it is now, behind the last call that let others in."""
        return any(y[0] == "load" and y not in self.old for y in term.parts(x))

    def learn(self, c, truth):
        self.aware |= c[0] != "extcodesize" and self.late(c)
        if (f := self.fits(c)) is not None and truth == f[2]:
            self.exact.add(op("add", *f[:2]))
        if c[0] == "slt" and all(self.width(y) < 256 for y in c[1:]):
            c = op("lt", *c[1:])
            if isinstance(c, int):
                return
            if c[0] == "iszero":
                c, truth = c[1], not truth
        for x, lo, hi in ((c, 1, 0), (c[1], 0, c[2]) if c[0] == "lt" and isinstance(c[2], int) else (None, 0, 0),
                          (c[2], c[1], 0) if c[0] == "lt" and isinstance(c[1], int) else (None, 0, 0)):
            if isinstance(x, tuple) and x[0] in ("calldatasize", "replysize"):
                a, b = self.sizes.get(x, (0, MOST))
                self.sizes[x] = ((max(a, 1), b) if truth else (0, 0)) if x is c else ((a, min(b, hi-1)) if truth else (max(a, hi), b)) if hi else \
                    ((max(a, lo+1), b) if truth else (a, min(b, lo)))
        if c[0] == "lt" and not truth:
            if (w := self.wraps(c)):
                up, a, b = w
                self.exact.add(op("add" if up else "sub", a, b))
            elif self.whole(c[1]) and self.whole(c[2]):
                self.exact.add(op("sub", c[1], c[2]))
        if c[0] == "lt" and truth:
            if self.whole(c[1]) and self.whole(c[2]):
                self.exact.add(op("sub", c[2], c[1]))
            self.positive |= {c[2], op("sub", c[2], c[1])}
            if self.below(c):
                self.exact.add(c[1])
            if isinstance(c[2], int) and (n := term.low(c[2]-1)):
                self.small[c[1]] = min(n, self.small.get(c[1], 256))
        if (h := wide.high(c)) and not truth:
            self.exact.add(op("mul", *h[:2]))
        if (m := self.product(c)) and truth == m[3]:
            self.exact.add(m[0])
            if all(y if isinstance(y, int) else y in self.positive for y in m[1:3]):
                self.positive.add(m[0])
        if c[0] == "eq" and truth or c[0] == "iszero" and truth or c[0] not in term.TRUTH and not truth:
            self.zero |= {op("sub", c[1], c[2]), op("sub", c[2], c[1])} if c[0] == "eq" else {c[1] if c[0] == "iszero" else c}
        if c[0] not in term.TRUTH and truth:
            self.positive.add(c)
            self.exact.add(op("sub", c, 1))
        if c[0] == "eq" and not truth:      # two words that differ have a difference
            self.positive |= {op("sub", c[1], c[2]), op("sub", c[2], c[1])}
            for x in (op("sub", c[1], c[2]), op("sub", c[2], c[1])):
                y = op("sub", x, 1)         # x is y + 1, and y is not the greatest word
                if isinstance(y, tuple) and (y[0] != "sum" or y in self.exact):
                    self.exact.add(x)


def member(name):
    """The name of a field in a record."""
    return (f"field{name}" if name[:1].isdigit() else name or "first").replace(".", "_")


def safe(name):
    """NAME, or with _ behind it if the language keeps the word for itself."""
    return name + "_"*(name in RESERVED)


def named_by_hash(entries):
    """The events of these declarations by their topic, and the errors by their selector as build.json writes it."""
    events, errors = {}, {}
    for e in entries:
        if e.get("type") in ("event", "error") and not e.get("anonymous") and not any(i["type"].startswith(("(", "tuple")) for i in e["inputs"]):
            hashed = topic(families.spelt(e))
            if e["type"] == "event":
                events.setdefault(hashed, e)
            else:
                errors.setdefault("0x"+hashed.to_bytes(32, "big")[:4].hex(), e)
    return events, errors


class Draft:
    def __init__(self, build, tables, way, lifted=None):
        self.build, self.tables, self.way = build, tables, way
        self.fixed = {x["key"]: x for x in (lifted or {}).get("fixed", ())}
        self.still = {int(s, 16): int(v, 16) for s, v in (lifted or {}).get("still", ())}
        self.size = (lifted or {}).get("runtime", {}).get("size", 0)
        # What the ABI does not have is declared in a source, see declared.py. It gets into the draft if the code uses it.
        (self.events, self.errors), (self.unlisted, unlisted) = named_by_hash(build.get("abi", [])), named_by_hash(build.get("declared", []))
        self.unlisted |= unlisted
        self.panics, self.building, self.matched = False, False, {}
        # Without a lock every method is open while another contract is called.
        self.open = [] if (lifted or {}).get("transient") else list(dict.fromkeys(m["signature"].partition("(")[0] for m in (lifted or {}).get("methods", ()) if m["selector"]))
        # Who is called: (method, argument) or ("", field) -> signature -> method. The first round of a draft finds them, the second one writes their types.
        self.endpoints, self.alias, self.current, self.viewing = {}, {}, "", False
        self.judged = {}    # the line of a call -> what stands behind its `else`
        self.asked, self.lenient = {}, set()    # call -> (endpoint, signature), and those of them whose answer can be empty
        self.renamed = set()                    # lines of the ABI for methods whose name the language keeps for itself
        self.known = foreign(build)
        self.case, self.limits, self.over, self.flows, self.vyper = None, {}, {}, set(), build.get("compiler", {}).get("name") == "vyper"     # for methods with texts, see texts.py

    def listed(self, names, hashed):
        """The event or error with this hash. If only a source declares it, the draft does so from now on."""
        if hashed not in names and hashed in self.unlisted:
            names[hashed] = self.unlisted[hashed]
        return names.get(hashed)

    def implied(self, c, truth, p):
        """The signature of a method or a call already says it: arguments and answers of their types, no ether, a contract that is there."""
        if c == ONE and not truth or c[0] in LOOKS and truth or c[0] == "ok" and truth or c[0] == "eq" and c[1] == NOTHING and c[2][0] == "extcodehash" and not truth:
            return True
        if (found := p.possible(c)) is not None:
            return found == {truth}
        if c[0] == "or" and not truth:
            return all(self.implied(x, False, p) if x[0] != "iszero" else self.implied(x[1], True, p) for x in c[1:])

        def typed(x):
            return width(p.inputs[x[1]][1]) if x[0] == "calldataload" and x[1] in p.inputs else width(w[1]) if x[0] == "replyword" and (w := p.answer(x)) else 0
        if c[0] == "eq" and truth:
            for x, y in (c[1:], c[:0:-1]):
                if isinstance(x, tuple) and isinstance(y, tuple) and (n := typed(y)):
                    if x[0] == "and" and x[2] == y and term.low(x[1]) == n or n == 1 and x == ("iszero", ("iszero", y)):
                        return True
        return truth and c[0] == "lt" and isinstance(c[2], int) and isinstance(c[1], tuple) and 0 < typed(c[1]) == c[2].bit_length()-1 and c[2] & (c[2]-1) == 0

    def settled(self, c, yes, no, p):
        """The way on if C is about lengths only and the other way fails, or does not exist."""
        found = p.possible(c)
        if found is None or len(found) != 1:
            return None
        good, bad = (yes, no) if True in found else (no, yes)
        for x in sizes(c):
            lo = p.sizes.get(x, (0, MOST))[0]
            for n in range(0 if x[0] == "replysize" else 4, lo, max(1, lo//40)):
                given = {y: n if y == x else p.sizes.get(y, (0, MOST))[0] for y in {x, *p.sizes}}
                if at(c, given) == (0 if True in found else 1) and not refuses(bad, given):
                    raise Unsaid("the code goes on with less data than the types need")
        return good

    def either(self, c, yes, no, p, until):
        """Many contracts take an empty answer of a token for `true`. Gives the condition and the way on if the code from here on does this."""
        n = next((x[1] for x in term.parts(c) if x[0] == "replysize"), None)
        answer = p.answers.get(n, ())
        if len(answer) != 1 or answer[0][1] != "bool":
            return None

        def way(size, value, ok=1):
            """Where the code gets to with this answer, as far as only the answer decides."""
            given, x, y, z = {("replysize", n): size, ("replyword", n, 0): value, ("ok", n): ok}, c, yes, no
            while (leaves := term.leaves(x)) and all(t in given or t[0] in LOOKS for t in leaves):     # the token is there
                b = y if at(x, given | {t: 1 for t in leaves if t[0] in LOOKS}) else z
                while b.end[0] == "join" and b.steps in ([], [("meet",)]) and b is not until:
                    b = b.end[1]
                if b is until or b.end[0] != "if" or any(x != ("meet",) and (x[0] != "read" or x[2][0] not in LOOKS) for x in b.steps):
                    return b
                x, y, z = b.end[1:4]
            return b if x is not c else None
        good = [way(0, 0), way(0, 1), *(way(k, 1) for k in (32, 33, 64, 1000))]
        bad = [way(32, 0), way(1, 1), way(31, 1)]
        if None in good or any(b is None or b.end[0] != "revert" for b in bad) or fails(good[2]) or not all(same(good[2], b) for b in good):
            return None
        self.lenient.add(self.asked[n])
        return [*self.refused(n, way(0, 0, 0), way(100, 0, 0), p), f"require {answer[0][0]}{self.otherwise(bad[0].end[1], p)}"], good[2]

    def refused(self, n, silent, loud, p):
        """Put the reason behind the call N. SILENT is where the code gets to if the call fails without data, LOUD with some.
        Gives a line for what one `else` cannot say."""
        def why(b):
            if b is None or b.end[0] not in ("revert", "invalid"):
                return None
            if b.end[0] == "invalid":
                return " else invalid"
            return " else its reason" if passes(b.end) else self.otherwise(b.end[1], p)
        one, two = why(silent), why(loud)
        if two == " else its reason" and one == "":     # nothing passed on is nothing
            one = two
        text = lambda x: "another one" if x is None or "TODO" in x else x[6:] or "empty"
        if one != two or one is None or "TODO" in one:
            return [f"// TODO if this call fails without data, the reason is {text(one)}, and with data {text(two)}"]
        lines, i = p.calls.get(n, ([""], 0))    # the draft has no line for a call that it can't write down
        if self.judged.setdefault((id(lines), i), (one, lines))[0] != one or n not in p.calls:    # another way may have come here before
            return [f"// TODO if this call fails, the reason is {text(one)} here"]
        lines[i] += one*(not lines[i].endswith(one))
        return []

    @staticmethod
    def after(b, given):
        """Where the code gets to if these words decide it, or None."""
        while b.end[0] in ("if", "join") and not b.steps:
            if b.end[0] == "join":
                b = b.end[1]
            elif (leaves := term.leaves(b.end[1])) and all(x in given for x in leaves):
                b = b.end[2] if at(b.end[1], given) else b.end[3]
            else:
                return None
        return b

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
        if isinstance(why, dict) and "error" in why and (e := self.listed(self.errors, why["error"])):
            args = self.words(pieces, 4, len(e["inputs"]))
            return f" else {e['name']}({', '.join(p.say(a, kind(i['type'])) for a, i in zip(args, e['inputs']))})"
        return f"  // TODO the reason is {why}"

    @staticmethod
    def words(pieces, skip, n):
        m = Memory()
        m.write(0, pieces)
        return [word(m.read(skip+32*i, 32)) for i in range(n)]

    def method(self, m, tree):
        # In solc 0.4 a function with the name of a view can do what it wants. The bytes say whether this one only looks.
        if any(x[0] in ("store", "tstore", "log", "create") or x[0] == "call" and x[2][0] == "call" for b in nodes(tree) for x in b.steps):
            m = {k: v for k, v in m.items() if k != "constant"} | {"stateMutability": "payable" if m.get("stateMutability") == "payable" else "nonpayable"}
        self.current, self.viewing = m["name"][:1].upper()+m["name"][1:], m.get("stateMutability") in ("view", "pure") or bool(m.get("constant"))
        self.outputs = [x for o in m["outputs"] for x in self.flat(o)]
        return self.around(m, self.text(m, tree) or self.lengths(tree, self.arguments(m)[0]))

    def around(self, m, body):
        self.outputs = [x for o in m["outputs"] for x in self.flat(o)]
        view = "view " if m.get("stateMutability") in ("view", "pure") else "payable " if m.get("stateMutability") == "payable" else ""
        outs = [self.typed(o["type"]) for o in self.outputs]
        if (name := safe(m["name"])) != m["name"]:
            self.renamed.add(f"    {name} as {m['name']}({', '.join(i['type'] for i in m['inputs'])})")
        head = f"  external {view}{name}({', '.join(self.arguments(m)[1])})" + (f": {outs[0]}" if len(outs) == 1 else f": ({', '.join(outs)})" if outs else "")
        body = [f"    // TODO the ABI has {x['name']} as one struct, and the language has no words for that" for x in m["inputs"] if x["type"].startswith("tuple")] + body
        return [f"{head} {{", *body, "  }"]

    def text(self, m, tree):
        """The body of a view that reads one string of the storage and nothing else. Its loops are not read, so the comparison
        with the code has to tell whether it shows the string as it is."""
        if m.get("stateMutability") != "view" or [o["type"] for o in m["outputs"]] not in (["string"], ["bytes"]):
            return None
        slots, p = [], Path(self, self.arguments(m)[0])
        if any(x[0] != "read" or x[2][0] != "load" for b in nodes(tree) for x in b.steps):
            return None
        for _, _, slot, _ in families.accesses(tree):
            slots.append(families.match(self.tables, slot, self.way))
        whole = {(t["name"], keys) for found, keys in slots for t in found if "of" not in t}
        parts = {(t["of"], keys[:-1]) for found, keys in slots for t in found if "of" in t}
        if len(whole) != 1 or not parts <= whole:
            return None
        (name, keys), = whole
        return [f"    return {p.name(next(t for t in self.tables if t['name'] == name), keys)}  // the loops are not read, compare with the code"]

    def receive(self, tree):
        self.current, self.outputs = "Receive", []
        return ["  receive() {", *self.whole(tree, {}), "  }"]

    def constructor(self, tree, why=None):
        """The constructor, or its head if nobody could follow it, with the reason WHY."""
        m = next((m for m in self.build.get("abi", []) if m.get("type") == "constructor"), {"inputs": []})
        self.outputs, self.building, self.current = [], True, "Constructor"
        body = [f"    // TODO {why}"] if why else self.lengths(tree, self.arguments(m)[0])
        self.building = False
        head = f"  constructor({', '.join(self.arguments(m)[1])}){' payable' if (m.get('stateMutability') == 'payable' if why else paid(tree)) else ''}"
        return [f"{head} {{", *body, "  }"] if body else [f"{head} {{}}"]

    @staticmethod
    def flat(o):
        """A struct of values without tails travels as its members."""
        if o["type"] == "tuple" and not re.search(r"\bbytes\b|string|\[\]", families.travels(o)):
            return [y for x in o["components"] for y in Draft.flat(x)]
        base, _, n = o["type"].rstrip("]").rpartition("[")
        return Draft.flat({**o, "type": base})*int(n) if n.isdigit() and int(n) <= 16 and base and base != "String" and base != "Bytes" else [o]

    def arguments(self, m):
        inputs, at, names = {}, 4, []
        for i, x in enumerate(m["inputs"]):
            name = (x["name"] or f"a{i}").lstrip("_") or f"a{i}"
            if name in RESERVED or name in {t["name"].partition(".")[0] for t in self.tables}:
                name += "_"
            parts = self.flat(x)
            if x["type"] == "tuple" and "tuple" not in {y["type"] for y in parts}:      # its fields travel one behind the other
                many = [f"{name}_{y['name'] or i}" for i, y in enumerate(parts)]
                names += [f"{n}: {self.typed_at((self.current, n), y['type'])}" for n, y in zip(many, parts)]
            else:
                many = [f"{name}[{i}]" for i in range(len(parts))] if len(parts) > 1 else [name]
                names.append(f"{name}: {self.typed_at((self.current, name), x['type'])}")
            if x["type"] == "string" and (self.current, name) in self.limits:
                names[-1] = f"{name}: String[{self.longest(self.current, name)}]"
            for n, y in zip(many, parts):
                inputs[at] = n, y["type"]
                at += 32
        return inputs, names

    def longest(self, method, name):
        """The greatest length of a text that a method takes. A creation cannot be longer than 49152 bytes in all."""
        return n if (n := self.limits[method, name]) is not None else 49152 if method == "Constructor" else 65535

    def typed(self, type):
        if type in ("string", "bytes"):
            return f"String[{max((self.longest(*x) for x in self.flows), default=256)}]"
        return "address" if type.startswith("contract ") else "uint8" if type.startswith("enum ") else type

    def lengths(self, tree, inputs):
        """The body of a method. If its loops hide what it does with texts, it is written for texts of fixed lengths, see texts.py."""
        body = self.whole(tree, inputs)
        names = [name for name, type in inputs.values() if type == "string"]
        kept = {t["of"]: ((hash_words(x["root"]) if x["steps"] else x["root"])+x["offset"], int(x["type"][7:-1]) if x["type"].startswith("String[") else None)
                for t in self.tables if "of" in t for x in self.tables if x["name"] == t["of"] and x["steps"] in ((), (("hash", 1),))}
        if not tree.again or not any("// TODO" in x for x in body) or not names and not any(
                "of" in t for _, _, slot, _ in families.accesses(tree) for t in families.match(self.tables, slot, self.way)[0]):
            return body
        find = lambda slot: families.match(self.tables, families.opened(slot, {}), self.way)
        try:
            for x in names:
                def refused(n):
                    case = texts.Case(inputs, {y: n if x == y else 0 for y in names}, {}, self.vyper, find)
                    return refuses(tree.again(case.words, case.olds), {("calldatasize",): case.end})
                if (self.current, x) not in self.limits:
                    self.limits[self.current, x] = texts.limit(refused)
            limits = {x: self.limits[self.current, x] for x in names}
            if None in limits.values() and any(most for _, most in kept.values()):
                for self.case in itertools.islice(texts.cases(inputs, limits, kept, self.vyper, find), 1):
                    for line in self.whole(tree.again(self.case.words, self.case.olds), inputs):
                        if (m := re.fullmatch(r" *(\w+) = (\w+)", line)) and limits.get(m[2], 0) is None and (most := kept.get(m[1], (0, None))[1]):
                            limits[m[2]] = self.limits[self.current, m[2]] = most
                            self.over[self.current, m[2]] = (f"    // TODO nobody checks the length of {m[2]}, and a text of more than {most} bytes goes beyond the end of {m[1]}")
            free = [self.over[self.current, x] for x in names if (self.current, x) in self.over] + [f"    // TODO the code takes a text of any length for {x}, and String[n] has a limit" for x in names if limits[x] is None and not self.building]
            some = []
            for short in (None, lambda t: ends.straight(meet.once(t))):     # where ways meet, a value can be a part of one text or of another
                found = set()
                for self.case in texts.cases(inputs, limits, kept, self.vyper, find):
                    found.add(tuple(self.whole(tree.again(self.case.words, self.case.olds), inputs, short)))
                    if len(found) > 1:      # one of them can have the reason
                        some = some or free + next((list(x) for x in found if any("// TODO" in y for y in x)), [])
                        break
                else:
                    if found and not any("// TODO" in x for x in list(*found)):
                        return free + list(*found)
                    some = some or free + [x for y in found for x in y]
            return some if len(some) >= len(body) else body     # with a gap of another kind, the way that says more, and here its true reason
        except Lost:
            return body
        finally:
            self.case = None

    def whole(self, tree, inputs, short=None):
        """The body of a method."""
        out, self.behind, self.blocks, self.lets, self.parted, self.lone = [], {}, 20_000, 0, set(), {}
        tree = (short or self.short)(tree)
        self.homes = homes(tree)
        self.sums = {x for x in families.terms(tree) if x[0] == "sum" and 0 < x[1] < 2**32}
        for x in self.block(tree, Path(self, inputs), "    "):
            out += [x] if isinstance(x, str) else [f"{x[1]}let {name} = {text}" for text, name in x[0].items()]
        return live_lines(out)

    def meeting(self, *ways):
        """The first block to which all of these ways lead, unless they fail, or None."""
        def after(b):
            """The blocks through which every way from here goes that does not fail. None stands for all."""
            if id(b) not in self.behind:
                e = b.end
                if e[0] == "join":
                    x = None if after(e[1]) is None else [e[1], *after(e[1])]
                elif e[0] == "if":
                    yes, no = after(e[2]), after(e[3])
                    x = yes if no is None else no if yes is None else [y for y in yes if any(y is z for z in no)]
                else:
                    x = None if e[0] in ("revert", "invalid") else []
                self.behind[id(b)] = x
            return self.behind[id(b)]
        first, *rest = (None if after(b) is None else [b, *after(b)] for b in ways)
        return next((x for x in first or () if all(any(x is y for y in r or ()) for r in rest)), None)

    def block(self, b, p, pad, until=None, reached=None):
        """The statements from here to the end of the call, or to the block UNTIL. The path that arrives there goes into REACHED."""
        out = []
        while True:
            if b is until:
                reached.append(p)
                return out
            try:
                self.blocks -= 1
                if self.blocks < 0:
                    raise Unsaid("too many ways to write down")
                self.steps(b, p, pad, out)
                e = b.end
                if e[0] == "join":
                    b = e[1]
                    continue
                if e[0] != "if":
                    return out + self.leave(e, p, pad)
                c, yes, no = e[1], ahead(e[2]), ahead(e[3])
                c, other = p.tidy(c)
                if other:
                    yes, no = no, yes
                if (found := self.either(c, yes, no, p, until)) is not None:
                    lines, b = found
                    out += [pad+x for x in lines]
                    continue
                if (good := self.settled(c, yes, no, p)) is not None:
                    b = good
                    continue
                if c[0] == "ok":
                    if not fails(no):
                        raise Unsaid("the code goes on after a call that has failed")
                    out += [pad+x for x in self.refused(c[1], *(self.after(no, {c: 0, ("replysize", c[1]): size}) for size in (0, 100)), p)]
                    b = yes
                    continue
                for bad, good, truth in ((no, yes, True), (yes, no, False)):
                    if not bad.steps and bad.end[0] in ("revert", "invalid"):
                        plain = bad.end[0] == "revert"
                        if p.decided(c, truth) or plain and reason(bad.end[1]) == "empty" and self.implied(c, truth, p):
                            pass
                        elif any(x[0] in LOOKS for x in term.leaves(c)) and self.implied(c, truth, p):
                            line = f"{pad}// TODO if there is no contract, the reason is {self.otherwise(bad.end[1], p)[6:] if plain else 'another one'}"
                            out += [line]*(line not in out)
                        else:
                            out.append(f"{pad}require {p.test(c, truth)}{self.otherwise(bad.end[1], p) if plain else ' else invalid'}")
                        p.learn(c, truth)
                        b = good
                        break
                else:
                    q, r = p.copy(), p.copy()
                    q.learn(c, True)
                    r.learn(c, False)
                    if id(b) not in self.parted and (place := self.meeting(yes, no)) is not None:
                        there = [], []
                        left, right = self.block(yes, q, pad+"  ", place, there[0]), self.block(no, r, pad+"  ", place, there[1])
                        if (all_ := there[0]+there[1]) and (both := p.merged(all_, place)):
                            out += choice(p, c, left, right, pad)
                            # What each way knows makes its values shorter.
                            both.sides = c, *(p.merged(x, place) if x else None for x in there)
                            b, p = place, both
                            continue
                        self.parted.add(id(b))      # not again, or the work would double with every condition around this one
                        q, r = p.copy(), p.copy()
                        q.learn(c, True)
                        r.learn(c, False)
                    # Whoever asks for a common place gets both ways up to there, also if they cannot go on as one.
                    left, right = self.block(yes, q, pad+"  ", until, reached), self.block(no, r, pad+"  ", until, reached)
                    return out + choice(p, c, left, right, pad)
            except Unsaid as x:
                return [*out, f"{pad}// TODO pc {b.last}: {x}"]

    def alone(self, p, x):
        """Bits and kind of the only field in a word of the storage, if it is narrower than the word and begins at its end."""
        if isinstance(x, tuple) and x[0] == "load" and len(found := p.tables(x[2])[0]) == 1 and found[0]["shift"] == 0 and found[0]["bits"] < 256:
            return found[0]["bits"], kind(found[0]["type"])
        return self.lone.get(x) if isinstance(x, tuple) else None

    def pick(self, p, x, pad, out):
        """A value that the two ways of a condition have left."""
        _, c, a, b = x[2]
        new, exact = ("left", x[1]), any(isinstance(y, tuple) and y[0] in EXACT for y in (a, b))
        if not exact and new in self.homes and len(found := p.tables(self.homes[new])[0]) > 1:      # a packed word, so each field has a choice
            for t in found:
                part = bitfield(new, t["shift"], t["bits"], p.width)
                self.choose(p, part, c, *(bitfield(y, t["shift"], t["bits"], p.width) for y in (a, b)), {kind(t["type"])}, pad, out)
            return
        kinds = {p.type(y) for y in (a, b) if y}
        if not exact and (field := self.alone(p, a) or self.alone(p, b)):
            n, _ = self.lone[new] = field
            a, b, test = (bitfield(y, 0, n, p.width) for y in (a, b, c))      # the other bits belong to nobody
            kinds = {field[1]}
            if field[1] == "bool" and test == a:
                a = 1
        self.choose(p, new, c, a, b, kinds, pad, out)

    def choose(self, p, new, c, a, b, kinds, pad, out):
        """A name for NEW, which is A if C holds and B otherwise."""
        p.kinds[new] = kinds.pop() if len(kinds) == 1 else "number"
        p.small[new] = max(p.width(a), p.width(b))
        ways = p.sides[1:] if p.sides and p.sides[0] == c else (None, None)
        for q in ways:
            if q:
                # A call may stand between the two ways and here. Its answer has a name, and what it could change has one too.
                q.said, q.kinds, q.answers, q.sizes, q.old = q.said | p.said, q.kinds | p.kinds, q.answers | p.answers, p.sizes | q.sizes, q.old | p.old
        one, two = (q.number(y) if isinstance(y, tuple) and y[0] in EXACT else q.say(y, p.kinds[new]) for y, q in ((a, ways[0] or p), (b, ways[1] or p)))
        if one == two:
            p.said[new] = one
            return
        p.said[new] = name = self.fresh(p)
        out.append(f"{pad}let {name} = if {p.test(c)} then {one} else {two}")

    def fresh(self, p):
        """A name that nothing has here."""
        self.lets += 1
        while (name := f"x{self.lets}") in {n for n, _ in p.inputs.values()} | {t["name"] for t in self.tables}:
            self.lets += 1
        return name

    def names(self, run, p, pad, out):
        """The names of a common place, one behind the other. A word from the storage can stand behind a change that needs another one of
        them, and the block does not know this order. So a name that cannot be said yet waits for the others."""
        while run:
            waiting, why = [], None
            for x in run:
                lines = []
                try:
                    self.pick(p, x, pad, lines)
                    out += lines
                except Unsaid as e:
                    waiting.append(x)
                    why = why or e
            if len(waiting) == len(run):
                raise why
            run = waiting

    def steps(self, b, p, pad, out):
        behind = 0
        for i, x in enumerate(b.steps):
            if i < behind:
                continue
            if x[0] == "read" and x[2][0] == "load":
                p.loads[x[2]] = tuple(y for y in p.stores if related(x[2][2], y[0]))
            elif x[0] == "store":
                p.stores.append((x[2], x[3]))
            elif x[0] == "log":
                topics, pieces = x[2:]
                e = self.listed(self.events, topics[0]) if topics and isinstance(topics[0], int) else None
                if e is None or sum(i["indexed"] for i in e["inputs"]) != len(topics)-1:
                    out.append(f"{pad}// TODO pc {x[1]}: an event that the ABI does not name")
                    continue
                rest, plainly = list(topics[1:]), [i for i in e["inputs"] if not i["indexed"]]
                data = self.words(pieces, 0, len(plainly))
                shown = self.outward(p, pieces, [i["type"] for i in plainly], data)
                args = [p.say(rest.pop(0), kind(i["type"])) if i["indexed"] else shown.pop(0) for i in e["inputs"]]
                out.append(f"{pad}emit {e['name']}({', '.join(args)})")
            elif x[0] == "meet":
                pass
            elif x[0] == "let" and ("left", x[1]) in p.said:
                pass
            elif x[0] == "let" and x[2] and x[2][0] == "either":
                run = list(itertools.takewhile(lambda y: y[0] == "let" and y[2] and y[2][0] == "either", b.steps[i:]))
                behind = i+len(run)
                self.names([y for y in run if ("left", y[1]) not in p.said], p, pad, out)
            elif x[0] == "let":
                name = self.fresh(p)
                out.append(f"{pad}let {name} = {p.number(x[2], name)}" if x[2] else f"{pad}let {name} = 0  // TODO {x[3]}")
                p.said["left", x[1]] = name
            elif x[0] == "fails":
                out.append(f"{pad}// TODO the loop can fail{self.otherwise(x[1].end[1], p) if x[1].end[0] == 'revert' else ' and take all gas'}, as in {x[2]} of {x[3]} runs")
            elif x[0] == "read" and x[2][0] in LOOKS or x[0] == "read" and (x[2][0] == "selfbalance" or x[2][0] == "balance" and x[2][2] == ("self",)) and not p.spent:
                pass        # a condition shows it
            elif x[0] == "call" and x[2][0] in ("call", "staticcall"):
                self.ask(p, x, pad, out)
            else:
                out.append(f"{pad}// TODO pc {x[1]}: {x[2][0] if isinstance(x[2], tuple) else x[0]}")

    def ask(self, p, x, pad, out):
        """A call. It needs an interface, and the place that the address comes from becomes an endpoint."""
        _, pc, (how, n), to, value, pieces, gas = x
        little = "" if any(y[0] == "gas" for y in term.parts(gas)) else f" with {term.most(gas)} gas"
        if little and (pieces or term.most(gas) > 2300):       # the language has it only for a payment, as `transfer` and `send` of Solidity and Vyper
            out.append(f"{pad}// TODO pc {pc}: this call passes on only a part of the gas: {term.show(gas)}")
        p.spent |= how == "call"
        if not pieces:
            if how != "call":
                raise Unsaid("a view without a method is asked")
            p.sizes["replysize", n], p.answers[n] = (0, MOST), ()
            old = self.let_in(p, pad, out)
            p.calls[n] = out, len(out)
            out.append(f"{pad}send({p.say(to, 'address')}, {p.say(value)}){little}{' during any' if self.open and not self.building else ''}")
            p.old = old | p.old
            return
        first = pieces[0] if isinstance(pieces[0], bytes) else b""
        m = self.known.get(first[:4].hex())
        if m is None:
            raise Unsaid(f"nobody has said which method 0x{first[:4].hex() or '?'} of another contract is")
        if any(i["type"] in ("string", "bytes") or i["type"].endswith("[]") for i in m["inputs"]+m["outputs"]):
            raise Unsaid(f"{m['name']} has an argument or an answer without a fixed length")
        if any(i["type"][:1] == "(" or i["type"].startswith("tuple") for i in m["inputs"]+m["outputs"]):
            raise Unsaid(f"{m['name']} has a record as an argument or an answer")
        # What has changed so far stands above the call. So its address and its arguments come after that, with the values from before.
        # As long as nothing has changed the language lets views in without a word, for they see what they saw before. Behind a
        # change the word is needed, and with all methods: the checker makes no difference between a call that only looks and others.
        opens = self.open and (how == "call" or how == "staticcall" and not self.viewing and (p.stores or p.moved))
        old = self.let_in(p, pad, out) if opens else {}
        # The bytes say whether the other contract may change something: solc 0.4 asks also a view with an ordinary call.
        way = "payable" if value != 0 else "view" if how == "staticcall" else "nonpayable"
        name, self.asked[n] = self.endpoint(p, to, m | {"stateMutability": way})
        place, signature = self.asked[n]
        if way == "view" and self.endpoints[place][signature]["stateMutability"] != "view":     # the second round of the draft sees both
            out.append(f"{pad}// TODO pc {pc}: {m['name']} is asked in two ways, and only one of them lets it change something")
        args = ", ".join(p.say(a, kind(i["type"])) for a, i in zip(self.words(pieces, 4, len(m["inputs"])), m["inputs"]))
        k = sum(len(a) > 0 for a in p.answers.values())
        names = [f"answer{k+1}" + (f"_{i+1}" if len(m["outputs"]) > 1 else "") for i in range(len(m["outputs"]))]
        p.answers[n] = tuple((a, o["type"]) for a, o in zip(names, m["outputs"]))
        p.sizes["replysize", n] = 32*len(names), MOST
        left = f"let {names[0]} = " if len(names) == 1 else f"let ({', '.join(names)}) = " if names else ""
        line = f"{pad}{left}call {name}.{m['name']}({args})" + (f" value {p.say(value)}" if value != 0 else "")
        if opens:
            line += " during any"
        p.calls[n] = out, len(out)
        out.append(line)
        p.old = old | p.old

    def let_in(self, p, pad, out):
        """What the path has changed so far is stored before a call without a lock, and others see it. In the call itself only what
        these changes touch is old. The answer has what is old after it: everything, also if the other one could only look, for the
        checker takes the state behind `during` as a new one."""
        if self.open and not self.building:
            gate, changed, p.moved, p.aware = Gate(), {slot for slot, _ in p.stores}, True, False
            out += [(gate, pad), *self.changes(p, pad, gate)]
            p.gate, p.touched = None, set()
            touched = {id(t) for slot in changed for t in p.tables(slot)[0]}
            p.stores = []
            old = {x: gate for x in p.loads}
            p.old = {x: g for x, g in old.items() if any(id(t) in touched for t in p.tables(x[2])[0])} | p.old
            return old
        return {}

    def endpoint(self, p, to, m):
        """The name of the callee. Its field or argument gets a type of its own."""
        x = to[2] if not isinstance(to, int) and to[0] == "and" and term.low(to[1]) == 160 else to
        if isinstance(x, int):
            raise Unsaid(f"a call to the fixed address 0x{x:040x}")
        if x[0] == "fixed" and x[1] in self.fixed:
            row = self.fixed[x[1]]
        elif x[0] == "load" and (f := p.part(to)):
            row = f[0]
        elif x[0] == "load" and len(p.tables(x[2])[0]) == 1:
            row = p.tables(x[2])[0][0]
        elif x[0] == "calldataload" and x[1] in p.inputs:
            row = p.inputs[x[1]]
        elif x[0] == "replyword" and p.answer(x) and x[1] in self.asked:       # the address is what another contract has answered
            row = self.asked[x[1]], x[2]//32
        else:
            raise Unsaid(f"a call to {term.show(x)}")
        name = p.value(to)
        signature = families.spelt(m)
        there = self.endpoints.setdefault(self.place(row), {})
        strength = ("view", "nonpayable", "payable").index
        if signature not in there or strength(there[signature]["stateMutability"]) < strength(m["stateMutability"]):
            there[signature] = m
        return name, (self.place(row), signature)

    def apart(self, t):
        """Whether another field of this record has other keys. Then each of them is a table of its own."""
        base = t["name"].partition(".")[0]
        return bool(t["keys"]) and any(x["keys"] != t["keys"] for x in self.tables if x["name"].partition(".")[0] == base)

    @staticmethod
    def single(name):
        base, _, last = name.partition(".")
        return safe(base) + (f"_{member(last)}" if last else "")

    def place(self, row):
        """What names a field, an immutable or an argument in both rounds of a draft."""
        if isinstance(row, tuple) and isinstance(row[0], tuple):
            (asked, signature), i = row
            return f"{asked[0]}.{asked[1]}.{signature}", signature.partition("(")[0]+(f"_{i+1}" if i else "")
        return (self.current, row[0]) if isinstance(row, tuple) else ("", row["name"])

    def typed_at(self, place, type):
        """The type at this place, which is an endpoint if somebody calls it."""
        if place not in self.endpoints:
            return self.typed(type)
        place = self.alias.get(place, place)
        name = place[1].replace(".", "_").strip("_")
        name = name[:1].upper()+name[1:]
        same = [q for q in self.endpoints if q != place and q[1] == place[1]]
        return name + (f"Of{place[0]}" if same and place[0] else "") + "_"*(name in RESERVED or name == self.build.get("contract"))

    def settles(self, t):
        """The value of a field that keeps what the constructor has given it, or None."""
        at = t["root"] + t["offset"]
        if t["steps"] or at not in self.still:
            return None
        if kind(t["type"]) != "text":
            return self.still[at] >> t["shift"] & (1 << t["bits"])-1
        apart = self.build.get("compiler", {}).get("name") == "vyper"
        n, base = self.still[at], at+1 if apart else hash_words(at)
        n = n if apart else n >> 1 if n & 1 else 0
        words = [self.still.get(base+i) for i in range((n+31)//32)] if n <= 1024 else [None]
        return None if None in words else constant(self.still[at], words, apart)

    def field(self, t):
        """The type of a field of the storage. Solidity keeps up to 31 bytes in one slot, and that is the only form that the checker knows."""
        if t["type"] in ("string", "bytes") and isinstance(text := self.settles(t), str) and len(text) < 32:
            return "String[31]"
        return self.typed_at(self.place(t), t["type"])

    def leave(self, e, p, pad):
        if e[0] == "revert":
            return [f"{pad}require false{self.otherwise(e[1], p)}"]
        if e[0] == "invalid":
            return [f"{pad}require false else invalid"]
        if e[0] not in ("return", "stop"):
            return [f"{pad}// TODO this way ends with {e[0]}"]
        gate = Gate()
        out = [(gate, pad), *self.changes(p, pad, gate)]
        if e[0] == "return" and self.building:      # the code that the constructor hands over, with its values
            code = Memory()
            code.write(0, e[1])
            for x in self.fixed.values():
                v = word(code.read(x["places"][0][0] if x["places"] else self.size+x["behind"], 32))
                out.append(f"{pad}{safe(x['name'])} = {p.say(v, kind(x['type']))}")
                self.meet(p, x, v)
        if e[0] == "return" and self.outputs:
            outs = self.outputs
            if self.case and any(o["type"] == "string" for o in outs):
                data = self.words(e[1], 0, len(outs))
                values = self.outward(p, e[1], [o["type"] for o in outs], data)
                return [*out, f"{pad}return " + (values[0] if len(values) == 1 else f"({', '.join(values)})")]
            if len(outs) == 1 and outs[0]["type"] in ("string", "bytes"):
                data = b"".join(x for x in e[1] if isinstance(x, bytes))
                if sum(len(x) if isinstance(x, bytes) else 0 for x in e[1]) < 64 or not all(isinstance(x, bytes) for x in e[1]):
                    raise Unsaid("a text that is no constant")
                n = int.from_bytes(data[32:64], "big")
                return [*out, f'{pad}return "{data[64:64+n].decode()}"']
            values = [p.say(v, kind(o["type"])) for v, o in zip(self.words(e[1], 0, len(outs)), outs)]
            out.append(f"{pad}return " + (values[0] if len(values) == 1 else f"({', '.join(values)})"))
        return out

    def outward(self, p, pieces, types, data):
        """The values of an event or an answer that these bytes encode, where DATA has the first words."""
        out, which = [None if t == "string" else p.say(x, kind(t)) for t, x in zip(types, data)], [i for i, t in enumerate(types) if t == "string"]
        if which:
            if not self.case:
                raise Unsaid("a text that is no constant")
            if (found := self.case.coded(pieces, which)) is None:
                raise Unsaid("a text that is not encoded in the usual way")
            for i, x in zip(which, found):
                if (what := self.quoted(p, x)) is None:
                    raise Unsaid("a text that is neither an argument, nor a field, nor a constant")
                out[i] = what
        return out

    def quoted(self, p, what, goes=True):
        """The expression for a text that texts.py has found, or None. If it GOES somewhere, its length counts for the types there."""
        if what is None:
            return None
        sort, x = what
        if sort == "text":
            return f'"{x.decode()}"' if x.isascii() and x.decode().isprintable() and not set(x) & set(b'"\\') else None
        if sort == "args" and goes:
            self.flows.add((self.current, x))
        return x if sort == "args" else p.name(next(t for t in self.tables if t["name"] == x), ())

    def changes(self, p, pad, gate):
        out, last = [], {}
        p.gate, p.touched = gate, set()
        for slot, value in p.stores:
            last[slot] = value
        heads, parts, rest = {}, {}, {}
        for slot, value in last.items():
            found, keys = p.tables(slot)
            for t in found:
                if "of" in t:
                    parts.setdefault(t["of"], []).append(value)
                    rest.setdefault(t["of"], {})[keys[-1] if keys else 0] = value
                elif t["type"].startswith(("string", "bytes", "String", "Bytes")) and t["type"][5:6] in ("", "g", "["):
                    heads[t["name"]] = value
        said = {k: None if (x := constant(v, parts.get(k, ()), self.vyper)) is None else f'"{x}"' for k, v in heads.items()}
        if self.case:
            said = {k: self.quoted(p, self.case.stored(heads[k], rest.get(k, {}))) or x for k, x in said.items()}
        for slot, value in last.items():
            found, keys = p.tables(slot)
            if said.get(name := found[0].get("of", found[0]["name"])) is not None:
                out += [f"{pad}{p.name(found[0], keys)} = {said[name]}"]*("of" not in found[0])
                continue
            for t in found:
                if lines := self.update(p, t, keys, slot, value, pad):
                    out += lines
                    p.touched.add(id(t))
                self.meet(p, t, value)
        return out

    def meet(self, p, t, value):
        """An address from an argument or an answer that goes into a field with an endpoint is one too."""
        v = bitfield(value, t.get("shift", 0), t.get("bits", 256), p.width)
        if self.place(t) not in self.endpoints or not isinstance(v, tuple):
            return
        row = p.inputs.get(v[1]) if v[0] == "calldataload" else (self.asked[v[1]], v[2]//32) if v[0] == "replyword" and p.answer(v) and v[1] in self.asked else None
        if row:
            self.endpoints.setdefault(self.place(row), {}).update(self.endpoints[self.place(t)])
            self.alias[self.place(row)] = self.place(t)

    def update(self, p, t, keys, slot, value, pad):
        """The change of one field: a credit or debit where the code adds to what it has read, otherwise a new value."""
        name = p.name(t, keys)
        new = bitfield(value, t["shift"], t["bits"], p.width)
        for x in p.loads:
            if x[2] != slot or x in p.old:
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
            if up and down:         # each line has to hold by itself, so this is one line
                if isinstance(d, tuple) and d[0] == "sum" and (text := p.sum(d)):
                    return [f"{pad}{name} += {text}"]
                if isinstance(e := op("sub", 0, d), tuple) and e[0] == "sum" and (text := p.sum(e)):
                    return [f"{pad}{name} -= {text}"]
                return [f"{pad}{name} = {p.sum(new) or f'{name} + {p.say(up)} - {p.say(down)}'}"]
            # Usually an invariant says why a debit without a test does not wrap around. But others were let in, no test has looked at
            # the storage since, and the amount is older. An invariant is about the storage alone, so it cannot help, and the code wraps.
            if isinstance(down, tuple) and p.old and not p.aware and not p.late(down) and new not in p.exact:
                break
            return [f"{pad}{name} += {p.say(up)}"]*(up != 0) + [f"{pad}{name} -= {p.say(down)}"]*(down != 0)
        return [f"{pad}{name} = {p.say(new, kind(t['type']))}"]


RESERVED = set("let require if then else return emit send call create each in where external view payable constructor transition function curve state "
               "entity relation endpoint interface enum const event error invariant receive contract abi during true false zero self msg block caller now paid "
               "sum product nondecreasing except indexed".split())


def signatures(text):
    """Methods in the form `view balanceOf(address): uint256`."""
    out = []
    for line in filter(None, map(str.strip, text.split("\n"))):
        head, _, result = line.partition(":")
        view, _, rest = head.rpartition("view ")
        name, _, args = rest.strip().rstrip(")").partition("(")
        out.append({"name": name, "inputs": [{"name": "", "type": a.strip()} for a in args.split(",") if a.strip()],
                    "outputs": [{"name": "", "type": a.strip()} for a in result.split(",") if a.strip()], "stateMutability": "view" if view or "view " in head else "nonpayable"})
    return out


# ERC-20, 4626 and wrapped ether. The names of other methods come from `interfaces` in build.json, name -> ABI.
COMMON = signatures("""
    transfer(address,uint256): bool
    transferFrom(address,address,uint256): bool
    approve(address,uint256): bool
    view balanceOf(address): uint256
    view allowance(address,address): uint256
    view totalSupply(): uint256
    view decimals(): uint8
    view convertToAssets(uint256): uint256
    view convertToShares(uint256): uint256
    withdraw(uint256)
""")


def draft(build, trees, tables, way, constructor=None, lifted=None, short=lambda tree: meet.shorter(ends.straight(meet.once(tree)))):
    """LIFTED is what lift.json has. It names the values that the constructor puts into the code. SHORT gives the tree of a
    method the form in which it is written, with loops as one value and each choice at one place."""
    d = Draft(build, tables, way, lifted)
    d.short = short
    abi = {families.spelt(m): m for m in build.get("abi", []) if m.get("type") == "function"}
    # What was not followed keeps its head, so that a person can fill it in.
    lost = {x["method"]: f"the lifter stops at pc {x['pc']}: {x['why']}" for x in (lifted or {}).get("problems", ())}
    for _ in range(2):
        why = None if constructor else lost.get("constructor")
        first, bodies = d.constructor(constructor, why) if constructor or why else ["  constructor() {}"], []
        for signature, tree in trees.items():
            m = abi.get(signature)
            bodies += ["", *(d.receive(tree) if signature == "receive()" else d.method(m, tree) if m else [f"  // TODO the method {signature} is not in the ABI"])]
    for signature, m in abi.items():
        if signature not in trees and signature in lost:
            try:
                bodies += ["", *d.around(m, [f"    // TODO {lost[signature]}"])]
            except (Unsaid, LookupError, TypeError, ValueError):
                bodies += ["", f"  // TODO {signature}: {lost[signature]}"]
    faces = {}
    for place, methods in d.endpoints.items():
        faces.setdefault(d.typed_at(place, ""), {}).update(methods)
    out = []
    homes = {}
    for place in d.endpoints:
        homes.setdefault(d.typed_at(place, ""), []).append(place)
    for name, methods in faces.items():
        out.append(f"interface {name}Methods {{")
        for signature, m in methods.items():
            kinds = [{d.typed_at(d.place(((home, signature), i)), o["type"]) for home in homes[name]} - {"address"} for i, o in enumerate(m["outputs"])]
            outs = ", ".join(min(k, default="address") for k in kinds)
            out.append("  " + {"view": "view ", "pure": "view ", "payable": "payable "}.get(m.get("stateMutability"), "") + f"{m['name']}({', '.join(d.typed(i['type']) for i in m['inputs'])})"
                       + (f": {outs}" if len(m["outputs"]) == 1 else f": ({outs})" if outs else ""))
        out += ["}", ""]
    out.append(f"contract {build.get('contract') or 'Lifted'} {{")
    word, mixed = reading(build, trees, constructor)
    out += [f"  decodes {word}"]*bool(word) + [f"  // TODO the code {x}" for x in mixed]
    out += [f"  endpoint {name} using {name}Methods" for name in faces]
    laws, done, tables = [], set(), [t for t in tables if "of" not in t]       # the words of a string belong to it
    for t in tables:
        base, _, last = t["name"].partition(".")
        if (base, t["keys"]) in done:
            continue
        done.add((base, t["keys"]))
        fields = [x for x in tables if x["name"].partition(".")[0] == base and x["keys"] == t["keys"]]
        keys = ", ".join("address" if kind(k) == "address" else k for k in t["keys"])
        if not t["keys"]:
            out += [f"  state {d.single(x['name'])}: {d.field(x)}" for x in fields]
            for x in fields:
                v, sort = d.settles(x), kind(x["type"])
                if isinstance(v, str) or v is not None and sort in ("number", "bool", "address"):
                    laws.append(f"  invariant {d.single(x['name'])} == " + (f'"{v}"' if isinstance(v, str) else Path(d, {}).say(v, sort)))
        elif last and d.apart(t):
            out += [f"  relation {d.single(x['name'])}({keys}): {d.typed_at(d.place(x), x['type'])}" for x in fields]
        elif len(fields) == 1 and not last:
            out.append(f"  relation {safe(base)}({keys}): {d.typed_at(d.place(t), t['type'])}")
        else:
            out.append(f"  relation {safe(base)}({keys}) {{")
            out += [f"    {member(x['name'].partition('.')[2])}: {d.typed_at(d.place(x), x['type'])}" for x in fields]
            out.append("  }")
    out += [f"  state {safe(x['name'])}: {d.typed_at(d.place(x), x['type'])}  // in the code, not in storage" for x in d.fixed.values()]
    out += laws
    for e in d.events.values():
        out.append(f"  event {e['name']}({', '.join(d.typed(i['type']) for i in e['inputs'])})")
    out += ["  error Panic(uint256)"]*d.panics
    for e in d.errors.values():
        out.append(f"  error {e['name']}({', '.join(d.typed(i['type']) for i in e['inputs'])})")
    lines = {f"    {d.typed_at(place, '')}Methods.{signature.replace(',', ', ')}: bool?" for place, signature in d.lenient} | d.renamed
    for e in d.events.values():     # The language indexes the first three addresses, unless this section says something else.
        usual = [k for k, i in enumerate(e["inputs"]) if i["type"] == "address"][:3]
        if [k for k, i in enumerate(e["inputs"]) if i["indexed"]] != usual:
            lines.add(f"    event {e['name']}({', '.join('indexed '*i['indexed'] + i['type'] for i in e['inputs'])})")
    if lines:
        out += ["", "  abi {", *sorted(lines), "  }"]
    out += ["", *first, *bodies, "}"]
    return "\n".join(out) + "\n"
