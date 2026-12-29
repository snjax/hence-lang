"""Hints for the checker. See design/CoreHints.md."""
import hashlib
import re
from collections import defaultdict

from . import gas, ir, upgrade
from .cfg import FAIL, RET
from .evm import MAX, disassemble


def digest(code):
    return {"size": len(code), "sha256": hashlib.sha256(code).hexdigest()}


# Expressions in loop annotations

TOKENS = re.compile(r"\s*(?:(\d+|0x[0-9a-fA-F]+)|([A-Za-z_$][\w$.'~]*)|(<=|>=|!=|=>|[-+*/%^()<>=,]))")
LEVELS = [["=>"], ["or"], ["and"], ["=", "!=", "<=", ">=", "<", ">"], ["+", "-"], ["*", "/", "%"], ["^"]]


def formula(text, name):
    """Parse a mathematical annotation into arrays. `name` resolves identifiers."""
    toks, pos = [], 0
    while pos < len(text.rstrip()):
        m = TOKENS.match(text, pos)
        if not m:
            raise ValueError(f"cannot read annotation {text!r}")
        toks.append(m.group().strip())
        pos = m.end()
    toks.append("")
    at = 0

    def atom():
        nonlocal at
        t = toks[at]
        at += 1
        if t == "(":
            e = level(0)
            if toks[at] != ")":
                raise ValueError(f"missing parenthesis in {text!r}")
            at += 1
            return e
        if t == "not":
            return ["not", atom()]
        if t == "MAX":
            return MAX
        if t[:1].isdigit():
            return int(t, 0)
        if toks[at] == "(":
            at += 1
            args = []
            while toks[at] != ")":
                args.append(level(0))
                if toks[at] == ",":
                    at += 1
            at += 1
            return [t, *args]
        return name(t)

    def level(k):
        nonlocal at
        if k == len(LEVELS):
            return atom()
        left = level(k+1)
        while toks[at] in LEVELS[k]:
            op = toks[at]
            at += 1
            right = level(k if op in ("=>", "^") else k+1)
            left = ["<=", right, left] if op == ">=" else ["<", right, left] if op == ">" else [op, left, right]
        return left
    e = level(0)
    if toks[at]:
        raise ValueError(f"unexpected {toks[at]!r} in {text!r}")
    return e


class Lost(Exception):
    """A word that is neither on the stack nor in memory."""


# Operations that an annotation may contain
KNOWN = {op: op for op in ("add", "mul", "div", "mod", "shl", "shr")}


def lost(e):
    """The words that an annotation needs and nothing holds any more: ["lost", history, words]."""
    if not isinstance(e, list):
        return set()
    return set(e[2]) if e[:1] == ["lost"] else set().union(*map(lost, e))


def pick(e):
    """Decide between the spellings of a number: the one that lacks the fewest words."""
    if not isinstance(e, list) or e[:1] == ["lost"]:
        return e
    if e[:1] == ["first"]:
        return min(map(pick, e[1:]), key=lambda x: len(lost(x)))
    return [pick(x) for x in e]


def settle(e):
    """An annotation as it goes into the file. A word that nothing holds any more keeps its history."""
    def strip(e):
        return e if not isinstance(e, list) else strip(e[1]) if e[:1] == ["lost"] else [strip(x) for x in e]
    return strip(pick(e))


class Terms:
    """SSA names of one routine as expressions over the call and earlier state."""
    def __init__(self, routine, selector):
        self.r, self.selector = routine, selector
        self.defs = {i.out: i for b in routine.g.blocks.values() for i in b.insts if i.out}
        # A word that lives in memory is computed under another name, but it can still be on the stack under its own.
        self.defs |= {i.out: i for b in routine.source.blocks.values() for i in b.insts if i.out in routine.spilled}
        self.free = {p for b in routine.source.blocks.values() for p in b.params}

    def term(self, a, depth=0):
        if isinstance(a, int):
            return a
        if a == "$sel":
            return self.selector
        kind = self.r.source.leaves.get(a)
        if kind:
            return list(kind)
        i = self.defs.get(a)
        if i is None or a in self.free or depth > 12 or i.op in ("call", "staticcall", "create", "mload", "returndatasize"):
            return a
        if i.op == "load":
            n = i.attrs["logical"]
            return ["load", n.attrs["family"], [self.term(k, depth+1) for k in n.args], n.attrs.get("field", "")]
        if i.op == "keccak":
            return a
        return [i.op, *(self.term(x, depth+1) for x in i.args)]


def missing(routine):
    """The words that annotations of loops need and the code drops: head -> names."""
    out = {}
    for b in routine.g.order():
        if routine.g.blocks[b].loop is not None:
            found = set()
            cut(routine, b, defaultdict(int), 0, found=found)
            if found:
                out[b] = found
    return out


def unsaid(routine):
    """Joins whose statement needs a word that is not there at the branch, with these words, and those with a choice in
    the condition of another one."""
    shared, lost, tangled = routine.g.shared(), {}, set()
    for b in routine.g.meets:
        found = set()
        if b in shared:
            law = cut(routine, b, defaultdict(int), 0, (0, shared[b][1]), found, shared[b][0])[0]["law"]
            if nested(law):
                tangled.add(b)
        if b not in shared or found:
            lost[b] = found
    return lost, tangled - lost.keys()


def nested(e, inside=False):
    """Whether a choice stands in the condition of another one, as in a limit on what is left after a cap."""
    if not isinstance(e, (list, tuple)):
        return False
    if e and e[0] == "ite":
        return inside or nested(e[1], True) or any(nested(x, inside) for x in e[2:])
    return any(nested(x, inside) for x in e)


def cut(routine, b, marks, selector, split=None, found=None, branch=None):
    """The state at a loop head or a join. Positions outside `vars` keep their incoming terms.

    `split` is the pc where paths part that go on from here as one, with the blocks between.
    Words that an annotation needs and nothing holds go into `found`. `branch` is the block of `split`.
    """
    g, block = routine.g, routine.g.blocks[b]
    terms = Terms(routine, selector)
    layout = routine.layouts[b]
    source = routine.source.blocks[b]
    out = []
    for p in source.params:
        at = ["memory", routine.spilled[p]] if p in routine.spilled else ["stack", layout.index(p)] if p in layout else None
        if at:
            out.append({"name": p, "at": at})
    # Words that hold nothing useful can differ between incoming paths.
    out += [{"name": f"_{i}", "at": ["stack", i]} for i, x in enumerate(layout) if x is None]
    # Each PUSH of such a field has a place of its own in the code, so the word on the stack is another one after each path.
    graven = [(i, routine.source.leaves[x]) for i, x in enumerate(layout) if routine.source.leaves.get(x, ("",))[0] == "hole"
              and (split or block.loop is not None)]
    out += [{"name": f"_{i}", "at": ["stack", i]} for i, _ in graven]
    are = [["=", ["stack", i], list(kind)] for i, kind in graven]
    tested = decided(g, terms, branch, split[1], layout) if branch and block.loop is None else set()
    out += [{"name": x, "at": ["stack", i]} for i, x in enumerate(layout) if x in tested]
    d = {"id": routine.label(b), "pc": marks[routine.label(b)], "kind": "loop" if block.loop is not None else "join",
         "method": routine.prefix, "line": block.line, "vars": out, "depth": len(layout),
         "stack": [f"_{i}" if x is None else terms.term(x) for i, x in enumerate(layout)]}
    if block.loop is None:
        # Everything some branch may have changed since it left the common path.
        d["memory"] = [[w, terms.term(x)] for w, x in sorted(g.known[b].items()) if x is not None]
        if not split:
            return d, None
    inside = g.natural(b) if block.loop is not None else set()
    if split:
        d["split"] = split[0]
        inside |= split[1]
    writes = sorted({i.write for x in inside for i in g.blocks[x].insts if i.write})
    d["clobbers"] = [list(w) for w in writes if not any(v["at"] == ["memory", w[0]] for v in out)]
    d["stores"] = sorted({i.attrs["family"].split("+")[0] for x in inside for i in g.blocks[x].insts if i.op == "store"})
    d["logs"] = any(i.op == "log" for x in inside for i in g.blocks[x].insts)
    if block.loop is None:
        d["law"] = are + statement(routine, b, branch, terms, {v["name"] for v in out} - tested, tested & set(layout), found)
        return d, None
    scope = block.loop.get("scope", {})

    def place(x, depth=0):
        """Where a word stands at the head, or how it is computed from such words."""
        if isinstance(x, int):
            return x
        if routine.source.leaves.get(x, ("",))[0] == "hole":
            return list(routine.source.leaves[x])
        if x in layout:
            return ["stack", layout.index(x)]
        if x in routine.spilled:
            return ["memory", routine.spilled[x]]
        kind = routine.source.leaves.get(x)
        if kind and kind[0] in ("arg", "callvalue", "caller", "self", "timestamp"):
            return list(kind)
        i = terms.defs.get(x)
        if kind or i is None or x in terms.free or depth > 12 or i.op not in KNOWN:
            raise Lost(x)
        return [KNOWN[i.op], *(place(a, depth+1) for a in i.args)]

    def lacks(x, depth=0):
        """The parts of a word that have no place."""
        try:
            place(x, depth)
            return []
        except Lost:
            i = terms.defs.get(x)
            if i is None or x in terms.free or depth > 12 or i.op not in KNOWN:
                return [x]
            return sorted({y for a in i.args for y in lacks(a, depth+1)})

    def name(t):
        if t == "unknown":
            return "?n"
        x = scope.get(t, t)
        x = routine.source.sub(x) if isinstance(x, str) else x
        try:
            return x if any(v["name"] == x for v in out) else place(x)
        except Lost:
            return ["lost", terms.term(x), lacks(x)]

    def read(text):
        e = formula(text, name)
        if found is not None:
            found.update(lost(pick(e)))
        return settle(e)
    loop = {"cut": d["id"]}
    if are or "invariant" in block.loop:
        loop["invariant"] = are + [read(x) for x in block.loop["invariant"].split(";")] if "invariant" in block.loop else are
    if "limits" in block.loop and RET in routine.params:
        # A loop of the method itself knows them from its path, and repeated facts only delay its proof.
        loop["invariant"] = loop.get("invariant", [])+[read(x) for x in block.loop["limits"].split(";")]
    if "measure" in block.loop:
        m = block.loop["measure"]
        loop["measure"] = read(m) if isinstance(m, str) else m
    if "bound" in block.loop:
        n = block.loop["bound"]
        loop["bound"] = read(n) if isinstance(n, str) else n
    if "solver" in block.loop:
        loop["solver"] = block.loop["solver"]
    if "below" in block.loop:
        loop["constraint"] = {k: [read(x) for x in block.loop[k].split(";")] for k in ("below", "above")}
    if "test" in block.loop:
        loop["test"] = read(block.loop["test"])
    if "top" in block.loop:
        loop["top"] = block.loop["top"]
    return d, loop


LIGHT = {"lt", "gt", "slt", "sgt", "eq", "iszero", "xor", "and", "or", "add", "sub", "shl", "shr", "not", "byte"}


def decided(g, terms, branch, between, held=()):
    """Words that may have a known value in one arm, because it has tested them. The checker writes the value then.

    A word that is `held` and only says whether a tested one is zero has a known value, too."""
    out, todo = set(), [g.blocks[branch].term[1]]
    for b in between:
        todo += [i.args[0] for i in g.blocks[b].insts if i.op == "guard"]
        if g.blocks[b].term[0] == "branch":
            todo.append(g.blocks[b].term[1])

    def root(x):
        while (i := terms.defs.get(x)) and i.op == "iszero":
            x = i.args[0]
        return x
    roots = set(map(root, todo))
    out |= {x for x in held if isinstance(x, str) and root(x) != x and root(x) in roots}
    while todo:
        x = todo.pop()
        i = terms.defs.get(x)
        if x in out or i is None or i.op not in LIGHT:
            continue
        out.add(x)
        todo += i.args if i.op in ("eq", "iszero", "xor", "and", "or") else ()
    return out


FLAGS = {"eq", "lt", "gt", "slt", "sgt", "iszero"}


def clause(e, side=True):
    """The conditions of which one has to hold, whether they are written with "or", "=>" or "not"."""
    op = e[0]
    if op == "not":
        return clause(e[1], not side)
    if side and op == "or":
        return set().union(*map(clause, e[1:]))
    if side and op == "=>":
        return clause(e[1], False) | clause(e[2])
    if op == "<" and e[1] == 0 or op == "=" and e[1] == 0:
        e, side = ["=", e[2], 0], side == (op == "=")
    return {(repr(e), side)}


def statement(routine, b, branch, terms, params, kept, found):
    """What the notes of a join say, over its words and those that were there at the branch.

    `kept` are words that have not changed, though the checker may show them in another form.
    A word that every arm computes in the same way from those at the branch has that value, and what
    every arm has checked about them holds. The compiler may have copied such code into the arms.
    What one arm alone has checked holds if its conditions do, also about a word that it hands over.
    """
    # The JUMPI finds its target and the condition on top.
    stack = [None, None, *routine.layouts["end", branch]]
    above, came = routine.g.above()
    between, todo = set(), list(came[b])
    while todo:
        x = todo.pop()
        if x != branch and x not in between:
            between.add(x)
            todo += came[x]
    inside = {i.out for x in between for i in routine.g.blocks[x].insts}

    def slot(x):
        """A slot that is known from the call alone."""
        kind, i = routine.source.leaves.get(x), terms.defs.get(x)
        if isinstance(x, int):
            return x
        if kind and kind[0] in ("arg", "caller"):
            return list(kind)
        if kind or i is None or i.op != "or":
            raise Lost(x)
        return ["or", *map(slot, i.args)]
    handed = {}    # words of one arm that a parameter of the join has afterwards

    def place(x, depth=0):
        if isinstance(x, int):
            return x
        if routine.source.leaves.get(x, ("",))[0] == "hole":
            return list(routine.source.leaves[x])
        if x in stack:
            return ["split", ["stack", stack.index(x)]]
        if x in routine.spilled:
            return ["split", ["memory", routine.spilled[x]]]
        if x in handed:
            return handed[x]
        kind = routine.source.leaves.get(x)
        if kind and kind[0] in ("arg", "callvalue", "caller", "self", "timestamp"):
            return list(kind)
        i = terms.defs.get(x)
        if i and i.op == "load" and not i.attrs["transient"] and x in inside:
            # Each arm may load the word under a name of its own. Arms that store something do not go on as one. A load
            # before the branch does not count: an `if` can have changed the word between the two.
            return ["split", ["store", slot(i.args[0])]]
        if kind or i is None or x in terms.free or depth > 12 or i.op not in {*KNOWN, "sub"}:
            raise Lost(x)
        args = [place(a, depth+1) for a in i.args]
        return ["%", ["-", ["+", args[0], 1 << 256], args[1]], 1 << 256] if i.op == "sub" else [KNOWN[i.op], *args]
    law = [["=", x, place(x)] for x in sorted(kept) if x in stack]
    valued = set()      # parameters whose value the statement says
    arms = [routine.g.blocks[x].term for x in came[b]]
    for x, *given in zip(routine.g.blocks[b].params, *(t[2] for t in arms if t[0] == "jump")):
        try:
            first, *others = map(place, given)
        except Lost:
            continue
        if x in params and all(e == first for e in others):
            law.append(["=", x, first])
            valued.add(x)

    def test(x, side):
        """The condition that the word x is not zero, or that it is."""
        i = terms.defs.get(x)
        op, args = (i.op, i.args) if i else ("", ())
        if op == "iszero":
            return test(args[0], not side)
        if op in ("eq", "lt", "gt"):
            left, right = map(place, args if op != "gt" else args[::-1])
            return ["=" if op == "eq" else "<", left, right] if side else \
                ["not", ["=", left, right]] if op == "eq" else ["<=", right, left]
        if op == "or" or op == "and" and all(terms.defs[a].op in FLAGS if a in terms.defs else False for a in args):
            return ["or" if (op == "or") == side else "and", *(test(a, side) for a in args)]
        zero = ["=", place(x), 0]
        return ["not", zero] if side else zero

    def passed(x):
        """What holds behind a guard on x: word -> condition. One guard can hold several checks, and each arm joins them in
        its own way."""
        i = terms.defs.get(x)
        if i and i.op == "or":
            return {w: e for a in i.args for w, e in passed(a).items()}
        try:
            return {x: test(x, False)}
        except Lost:
            return {}

    def checked(x):
        """What the code has checked between the branch and the end of the block x: word -> condition. Where ways meet, it
        is what each of them has checked."""
        known = {branch: {}}

        def within(x, y):
            while y in between and y != x:
                y = above.get(y)
            return x == y

        def upto(x):
            if x not in known:
                # The way back to the head of a loop has passed the head.
                ways = [upto(y) for y in came[x] if (y == branch or y in between) and not within(x, y)]
                first, *others = ways or [{}]
                known[x] = {w: e for w, e in first.items() if all(e in o.values() for o in others)}
                for i in routine.g.blocks[x].insts:
                    if i.op == "guard":
                        known[x] |= passed(i.args[0])
            return known[x]
        return upto(x)
    tests = [checked(x) for x in came[b]]
    first, *others = [list(t.values()) for t in tests]
    law += [e for k, e in enumerate(first) if e not in law and e not in first[:k] and all(e in o for o in others)]

    def otherwise(x):
        """What holds if the paths have not come through the block x: for each branch on the way the other side."""
        out, to = [], b
        while to != branch:
            t = routine.g.blocks[x].term
            if t[0] == "branch" and t[2] != t[3] and (to == b or came[to] == [x]):
                out.append(test(t[1], to != t[2]))
            x, to = above.get(x), x
        return out
    def names(e):
        return set().union(*map(names, e)) if isinstance(e, list) else {e}
    def summed(e):
        """Whether a number has to be calculated from others somewhere in e: two in one chain of sums and differences, such as
        x + 1000 + 2^256, or an operation on numbers alone."""
        def numbers(e):
            if isinstance(e, list):
                return sum(map(numbers, e[1:])) if e[0] in ("+", "-") else 0
            return isinstance(e, int)
        return isinstance(e, list) and (numbers(e) > 1 or e[0] in ("*", "mul", "/", "%", "^", "shr", "shl")
                                        and all(isinstance(x, int) for x in e[1:]) or any(map(summed, e)))
    def connected(e):
        while isinstance(e, list) and e[0] == "not":
            e = e[1]
        return isinstance(e, list) and e[0] in ("and", "or", "=>")
    alone = []
    if len(arms) > 1:
        for x, t, known in zip(came[b], arms, tests):
            if t[0] != "jump":
                continue
            handed = {v: p for p, v in zip(routine.g.blocks[b].params, t[2]) if p in params and not isinstance(v, int)}
            # A check that all arms made about their own word says nothing about a parameter without a value: nobody
            # knows then that this arm has handed over that word.
            own = [e for c, e in checked(x).items() if known.get(c) not in law or names(e) & (set(params) - valued)]
            try:
                sides = otherwise(x)
            except Lost:
                continue
            # A check of one arm is stated only under plain comparisons and only if it leaves the kernel no numbers to add up.
            # The tests of a long division stand under nested conditions about its words, and no path has needed them so far.
            # A difference from a number is `1000 + 2^256 - x` here: where the kernel adds the two while it unfolds the
            # statement, it counts and ends with a deep recursion.
            if not any(connected(e) for e in sides):
                alone += [e for e in (["or", *sides, e] for e in own) if not summed(e)]
        handed = {}
    for n in routine.g.blocks[b].notes:
        def name(t):
            if t == "unknown":
                return "?n"
            kind, k = t[1], t[2:]
            if kind == "e":
                return [k]
            if kind == "l":
                slot = n.attrs["slots"][int(k)]
                if slot is None:
                    return ["lost", t, [t]]
                if slot[0] == "hole":
                    return list(slot)
                if slot[0] == "lanes":
                    key = slot[1]
                    key = routine.source.leaves.get(key[1], ("",)) if key[0] == "word" else key
                    if key[0] not in ("arg", "caller"):
                        return ["lost", t, [t]]
                    values = [["split", ["field", a, s, b] if b < 256 else ["store", a]] for a, s, b in slot[2]]
                    e = values[-1]
                    for i in reversed(range(len(values)-1)):
                        e = ["ite", ["=", list(key), i], values[i], e]
                    return e
                at, shift, bits = slot
                if isinstance(at, tuple):
                    key, base = at
                    key = routine.source.leaves.get(key[1], ("",)) if key[0] == "word" else key
                    if key[0] not in ("arg", "caller"):
                        return ["lost", t, [t]]
                    at = ["or", list(key), base] if base else list(key)
                return ["split", ["field", at, shift, bits] if bits < 256 else ["store", at]]
            x = n.args[int(k)]
            if x in params:
                return x
            try:
                return place(x)
            except Lost:
                return ["lost", terms.term(x), [x]]
        for text in n.attrs["law"].split(";"):
            e = pick(formula(text, name))
            if found is not None:
                found.update(lost(e))
            law.append(settle(e))
    # What a note or a check of all arms says already would only make the proofs longer.
    said = [clause(e) for e in law]
    law += [e for e in alone if not any(c <= clause(e) for c in said)]
    return law


def granted(routine):
    """What a function takes for granted about its arguments. Every caller owes it, and all that the function owes may use it."""
    law = []
    for n in routine.g.blocks[routine.g.entry].notes:
        def name(t):
            x = n.args[int(t[2:])]
            return x if isinstance(x, int) else ["stack", routine.params.index(x)]
        if all(isinstance(x, int) or x in routine.params for x in n.args):
            law += [formula(text, name) for text in n.attrs["law"].split(";")]
    return law


def entries(places, logical):
    """The Lean layout and the place of every storage family field."""
    layout, index = [], {}
    for p in places.values():
        if p.transient or p.kind == "code":
            continue
        k = len(layout)
        words = len({f.offset for f in p.fields})
        if p.kind == "scalar":
            layout.append({"scalar": [p.base+i for i in range(words)]})
        elif p.kind == "direct":
            layout.append({"direct": [hex(p.base + p.stride*i) for i in range(words)], "bits": p.json()["keyBits"]})
        elif p.kind == "row":
            steps = [{"row": 1 << shift, "size": 1 << ir.scalar_bits(key)} for key, shift in zip(p.keys, p.shifts())]
            layout.extend({"root": p.base + p.stride*i, "steps": steps, "fields": 1} for i in range(words))
        else:
            layout.append({"hashed": p.base, "widths": p.json()["widths"], "fields": words})
        for f in p.fields:
            entry, field = (k + f.offset, 0) if p.kind == "row" else (k, f.offset)
            index[f.name if logical else f"{p.name}.{f.name}" if f.name else p.name] = {"entry": entry, "field": field, "shift": f.shift}
            if logical and ".@" in f.name:
                index[f.name].update(part="lane", width=f.bits)
    hashed = [p for p in places.values() if p.kind == "hashed" and not p.transient]
    fields = max((len({f.offset for f in p.fields}) for p in hashed), default=1)
    return {"entries": layout, "tagBytes": 12 if hashed and hashed[0].joined else 32,
            "fieldBits": (fields-1).bit_length()}, index


def located(e, first):
    """An annotation with places in the code where it names holes. All places of one hole have the same value."""
    if isinstance(e, dict):
        return {k: located(x, first) for k, x in e.items()}
    if not isinstance(e, (list, tuple)):
        return e
    return ["code", *first[e[1]]] if len(e) == 3 and e[0] == "hole" else [located(x, first) for x in e]


def named(program, family, field):
    """The name of a field in the places."""
    return field if program.logical else f"{family}.{field}" if field else family


def describe(program, places, routines, shares, runtime, creation, start, marks, spots, shared, holes=(), first={}):
    """`first` is one place of each hole by its number, with its width."""
    old = {n: p for n, p in places.items() if n.startswith(upgrade.OLD)}
    places = {n: p for n, p in places.items() if n not in old}
    layout, index = entries(places, program.logical)
    after = program.follows and {k: program.follows[k] for k in ("tagBytes", "fieldBits")}
    if after:
        layout |= after
    out = {"format": "hence-core-hints/1", "name": program.name, "runtime": digest(runtime),
           "creation": digest(creation) | {"runtimeOffset": start, "argsOffset": start+len(runtime)},
           "layout": layout, "places": index,
           "families": [p.json() for p in places.values() if not p.transient and p.kind != "code"],
           "transient": [p.json() for p in places.values() if p.transient],
           "methods": [], "functions": [], "cuts": [], "loops": [], "calls": []}
    for at, width, (family, field, keys) in holes:
        # These bytes of the runtime hold this entry of the field. The constructor puts it there.
        index.setdefault(named(program, family, field), {"code": []})["code"].append([at, width, *keys])
    heads, tops, meets, splits = {}, {}, {}, {}
    branches = {stack: pc for pc, op, _, stack in spots if op == "branch"}
    tags = {m.signature: m.selector for m in program.methods}
    for name, r in [*routines.items(), *shares.items()]:
        tag = tags.get(name, 0)
        tops[name], shared_ = r.g.top, r.g.shared()
        for b in r.g.order():
            block = r.g.blocks[b]
            joins = len(r.g.preds()[b]) > 1
            if b == r.g.entry or not (block.loop is not None or joins):
                continue
            split = None
            if b in shared_ and r.label(shared_[b][0]) in branches:
                split = branches[r.label(shared_[b][0])], shared_[b][1]
                splits[split[0]] = marks[r.label(b)]
            d, loop = located(cut(r, b, marks, tag, split, branch=shared_[b][0] if split else None), first)
            out["cuts"].append(d)
            meets[d["pc"]] = [v["at"][1] for v in d["vars"] if v["at"][0] == "stack"]
            if loop:
                out["loops"].append(loop)
                heads[d["pc"]] = loop.get("bound"), [v["at"][1] for v in d["vars"] if v["at"][0] == "stack"]
    helps = {}
    for pc, op, inst, stack in spots:
        if op in ("call", "staticcall", "create"):
            n = inst.attrs.get("logical")
            ours = bool(n) and "library" in n.attrs
            if ours:
                helps[pc] = n.attrs["library"]
            out["calls"].append({"pc": pc, "kind": op, "line": inst.line,
                                 "signature": inst.attrs.get("signature"), "results": list(n.out) if n else []}
                                | ({"creates": inst.attrs["name"]} if op == "create" else {}) | ({"library": True} if ours else {}))
    lock = places.get(ir.LOCK)
    if lock and lock.transient:
        # The instructions of the lock. A store follows the pushes of its value and of the slot.
        sites = [{"pc": pc, "op": "tload", "line": inst.line} if op == "load" else
                 {"pc": pc, "op": "tstore", "line": inst.line,
                  "value": inst.args[-1] if isinstance(inst.args[-1], int) else "entry"}
                 for pc, op, inst, _ in spots if op in ("load", "store") and inst.attrs["family"].split("+")[0] == ir.LOCK]
        out["lock"] = {"slot": lock.base, "windows": [[v, names] for v, names in program.windows.items()], "sites": sites}
    if program.library:
        out["library"] = {name: digest(code) | {"offset": len(runtime)-distance, "size": len(code)}
                          for name, (code, distance) in program.library.items()}
    if program.version:
        out["version"] = program.version
    bounds, idle, rounds, arms = gas.claims(upgrade.mask(runtime) if program.version else runtime, program, heads, tops, meets,
                              {marks[f"{f}/entry"]: len(r.params)-1 for f, r in shares.items()}, splits, helps, {at for at, *_ in holes})
    at = {d["id"]: d["pc"] for d in out["cuts"]}
    for d in out["cuts"]:
        if "split" in d:
            d["arms"] = arms.get(d["split"], 0)
    for loop in out["loops"]:
        if at[loop["cut"]] in rounds:
            loop["price"] = rounds[at[loop["cut"]]]
    for m in program.methods:
        r = routines[m.signature]
        out["methods"].append({"name": m.name, "signature": m.signature, "selector": f"0x{m.selector:08x}",
                               "entry": marks[r.label(r.g.entry)], "line": m.line, "gas": bounds[m.signature]})
    for name, r in shares.items():
        # The caller pushes the return address on top of the arguments.
        out["functions"].append({"name": name, "entry": marks[f"{name}/entry"], "stack": ["$ret", *r.params[1:]],
                                 "results": r.g.method.results, "memory": r.g.top, "granted": granted(r)})
    if program.receive:
        r = routines["receive"]
        out["receive"] = {"entry": marks[r.label(r.g.entry)], "line": program.receive.line, "gas": bounds["receive"]}
    out["idle"] = idle
    if after:
        # The storage that the method finds which changes it. The versions share all places.
        changed, where = entries(old, program.logical)
        out["move"] = {"method": program.follows["method"], "layout": changed | after, "places": where,
                       "blank": program.follows["blank"]}
    lines = {marks[r.label(b)]: r.g.blocks[b].line for r in [*routines.values(), *shares.values()]
             for b in r.g.order()}
    lines |= {pc: inst.line for pc, op, inst, _ in spots if inst.line}
    out["lines"] = [[pc, n] for pc, n in sorted(lines.items()) if n]
    out["fail"] = marks[FAIL]
    return out
