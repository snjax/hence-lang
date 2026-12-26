"""Ways of a condition that go on in the same code with other values, for the drafts of draft.py.

The lifter follows every path with the values that it has, so `x = c ? a : b` doubles everything behind it. A person writes
`let x = if c then a else b` and goes on once. `shorter` does that: from the end of the tree to its beginning it looks at both ways
of each condition for the first place of the code that they share, and compares what stands behind it. If only values differ, both
ways lead to one block, which begins with

    ("meet",)                               the block has all that was written since the condition
    ("read", pc, word, "before")            the word is what the slot had before the condition, or before what this block wrote so far
    ("let", n, ("either", c, a, b), "")     ("left", n) is A if C holds and B otherwise

These are no differences:

- One way has read a slot already that the other one reads later.
- One way has written a slot that the other one has not. Then both write it, the other one with the value that was there.
- One way makes a test whose end the other one knows. Then both make it, and only one of them can go wrong there.
"""
import collections
import itertools

from . import term
from .ends import Several, inside, mentions, ways
from .loops import EXACT
from .walk import PLAIN, Block, nodes, related

FIRST = 1_000_000   # the numbers of new names
MOST = 1500         # so many pairs of blocks are compared for one place
ALL = 150_000       # and so many for a whole method. After that its ways stay apart, which is longer to read but not wrong
NAMES = 5           # and a place with more different values is left alone
LOADS = "load", "tload"
LOOKS = *LOADS, "extcodesize", "extcodehash"
WRITES = "store", "tstore"


def shorter(tree):
    """The same tree, where ways meet again that only differ in values."""
    count, tree = itertools.count(FIRST), cut(tree)
    for _ in range(2):      # a slot can depend on what stands in another one
        tree = again(tree, count)
    names = {}
    return Meet(valued(tree, names), count, names).tree


def cut(tree):
    """The tree with a block of its own for each place of the code that several blocks run through."""
    order = forward(tree)
    often, done = collections.Counter(m.state.pc for b in order for m in b.marks), {}
    for b in reversed(order):
        end = tuple(done[id(x)] if isinstance(x, Block) else x for x in b.end)
        marks = sorted((m for m in b.marks if often[m.state.pc] > 1), key=lambda m: (m.steps, m.asked, m.gas))
        to, asked, gas = len(b.steps), len(b.asked), b.gas
        for m in reversed(marks):
            end = "join", Block(m.state.pc, b.steps[m.steps:to], end, gas-m.gas, b.size, b.last, b.asked[m.asked:asked], begin=begin(m.state))
            to, asked, gas = m.steps, m.asked, m.gas
        done[id(b)] = Block(b.pc, b.steps[:to], end, gas, b.size, b.last, b.asked[:asked])
    return done[id(tree)]


def begin(s):
    """The words of the stack and of the memory."""
    out = [(i, x) for i, x in enumerate(s.stack)]
    for base, area in s.memory.areas.items():
        for at, p in area.items():
            if isinstance(p, bytes):
                out += [((base, at+i), int.from_bytes(p[i:i+32], "big")) for i in range(0, len(p)-31, 32)]
            elif p[0] == "word" and p[2:] == (0, 32):
                out.append(((base, at), p[1]))
    return tuple(out)


# --- Names -------------------------------------------------------------------------

def forward(tree):
    """All blocks, each one after those that lead to it."""
    order, seen, todo = [], set(), [(tree, False)]
    while todo:
        b, end = todo.pop()
        if end:
            order.append(b)
        elif id(b) not in seen:
            seen.add(id(b))
            todo.append((b, True))
            todo += [(x, False) for x in ways(b)]
    return order[::-1]


def changes(x):
    """Whether a step can change the storage behind the back of the code."""
    return x[0] == "create" or x[0] == "call" and x[2][0] != "staticcall"


def again(tree, count):
    """The tree with one name for a word that is read again and has not changed since, as after a loop, and with different names for
    different contents. The same instruction can read a slot before a change on one path and behind it on another one."""
    at = {id(tree): (frozenset(), None, {})}     # what was written since the last call, this call, and word -> the group of its reads
    above, keys, reads, order = [], [], {}, forward(tree)

    def top(g):
        while above[g] != g:
            above[g] = g = above[above[g]]
        return g
    for b in order:
        written, call, now = at[id(b)]
        now = dict(now)
        for i, x in enumerate(b.steps):
            if x[0] in WRITES:
                written |= {x[2]}
            elif changes(x):
                written, call = frozenset(), x[2]
            elif x[0] == "read" and x[2][0] in LOADS:
                r = x[2]
                reads[id(b), i] = now[r] = len(above)
                above.append(len(above))
                keys.append({(r, written, call) if any(related(r[2], s) for s in written) else (r[0], r[2], call)})
        for x in ways(b):
            if id(x) not in at:
                at[id(x)] = written, call, dict(now)
                continue
            old, _, there = at[id(x)]
            for r, g in now.items():
                if (m := there.setdefault(r, g)) != g and (g := top(g)) != (m := top(m)):
                    above[g] = m
                    keys[m] = keys[m] | keys[g]
            at[id(x)] = old | written, call, there
    names, done = {}, {}

    def name(r, g):
        g = top(g)
        return r[0], names.setdefault(next(iter(keys[g])) if len(keys[g]) == 1 else g, next(count)), r[2]
    for b in reversed(order):
        now, steps = Names({r: name(r, g) for r, g in at[id(b)][2].items()}), []
        start = swap(b.begin, now)
        for i, x in enumerate(b.steps):
            if (id(b), i) in reads:
                now[x[2]] = name(x[2], reads[id(b), i])
            steps.append(swap(x, now))
        asked = [("fact", swap(x[1], now), x[2]) for x in b.asked if x[0] == "fact"]
        done[id(b)] = Block(b.pc, steps, ended(tuple(done[id(x)] if isinstance(x, Block) else swap(x, now) for x in b.end)), b.gas, b.size, b.last, asked,
                             begin=start)
    return done[id(tree)]


def valued(tree, names):
    """The tree with one name for one value. NAMES gets value -> number."""
    new, done, order = Names(), {}, forward(tree)
    for b in order:
        for x in b.steps:
            if x[0] == "let" and x[2] is not None:
                new["left", x[1]] = "left", names.setdefault(value(x[2], new), x[1])
    for b in reversed(order):
        steps = [("let", new["left", x[1]][1], value(x[2], new), x[3]) if x[0] == "let" and x[2] is not None else swap(x, new) for x in b.steps]
        asked = [("fact", swap(x[1], new), x[2]) for x in b.asked if x[0] == "fact"]
        done[id(b)] = Block(b.pc, steps, ended(tuple(done[id(x)] if isinstance(x, Block) else swap(x, new) for x in b.end)), b.gas, b.size, b.last, asked,
                             begin=swap(b.begin, new))
    return done[id(tree)]


def value(e, new):
    """The expression of a let with other words."""
    if isinstance(e, tuple) and e and (e[0] in EXACT or e[0] in ("max", "min", "either")):
        return e[0], *(value(x, new) for x in e[1:])
    return swap(e, new)


class Names(dict):
    """word -> word. Terms share their parts, so what was replaced is remembered until there is another name."""

    def __init__(self, *xs):
        super().__init__(*xs)
        self.seen = {}

    def __setitem__(self, k, v):
        if self.get(k) != v:
            super().__setitem__(k, v)
            self.seen = {}


def swap(x, new):
    """X with other words, in the normal form of term.py."""
    if not isinstance(x, (tuple, list)) or x[:1] == ("fails",):     # a word of its loop
        return x
    if (old := new.seen.get(id(x))) is not None:
        return old[1]
    if isinstance(x, tuple) and x in new:
        out = new[x]
    elif isinstance(x, tuple) and x and x[0] == "sum":
        ys = [swap(t, new) for t, _ in x[2]]
        out = x
        if any(y is not t for y, (t, _) in zip(ys, x[2])):
            out = x[1]
            for y, (_, k) in zip(ys, x[2]):
                out = term.add(out, term.scale(y, k))
    else:
        ys = [swap(y, new) for y in x]
        out = x if all(a is b for a, b in zip(ys, x)) else tuple(ys) if x[0] not in PLAIN else term.op(ys[0], *ys[1:])
    new.seen[id(x)] = x, out        # X stays alive, so its id stays its own
    return out


def asks(x):
    """The numbers of the calls whose answers or outcome X mentions."""
    if not isinstance(x, (tuple, list)):
        return set()
    if x[:1] and x[0] in ("replyword", "replysize", "reply", "ok", "created"):
        return {x[1]}
    return set().union(*map(asks, x))


def common(a, b):
    """What two sums share, and the rest of each."""
    def parts(t):
        return (t[1], dict(t[2])) if isinstance(t, tuple) and t[0] == "sum" else (t, {}) if isinstance(t, int) else (0, {t: 1})
    (c, x), (d, y) = parts(a), parts(b)
    both = {t: k for t, k in x.items() if y.get(t) == k}
    rest = [term.total(0, {t: k for t, k in z.items() if t not in both}) for z in (x, y)]
    return (term.total(c, both), *rest) if c == d else (term.total(0, both), term.add(rest[0], c), term.add(rest[1], d))


# --- The tree ------------------------------------------------------------------------

def ended(e):
    """The end of a block. A test of equal names has a known answer."""
    return ("join", e[2] if e[1] else e[3]) if e[0] == "if" and isinstance(e[1], int) else e


def copy(b, change):
    """The block with other ones behind it, or itself."""
    xs = [change(x) if isinstance(x, Block) else x for x in b.end]
    return b if all(x is y for x, y in zip(xs, b.end)) else Block(b.pc, b.steps, tuple(xs), b.gas, b.size, b.last, b.asked, begin=b.begin)


def once(tree):
    """The tree without the loops from which no way leads back to their head. What stands there gets the words of the arrival."""
    done, keep = {}, []

    def go(b, new):
        if (id(b), id(new)) in done:
            return done[id(b), id(new)]
        e, steps = b.end, swap(b.steps, new) if new else b.steps
        if e[0] == "loop" and not inside(b):
            more = Names({**new, **{e[1].name(p): swap(v, new) if new else v for p, v in zip(e[1].places, e[3].values)}})
            keep.append(more)
            end = "join", go(e[2], more)
        else:
            end = tuple(go(x, new) if isinstance(x, Block) else swap(x, new) if new and isinstance(x, tuple) else x for x in e)
        out = done[id(b), id(new)] = b if not new and all(x is y for x, y in zip(end, e)) else \
            Block(b.pc, steps, ended(end), b.gas, b.size, b.last, b.asked, () if new else b.marks)
        return out
    return go(tree, Names())


def holds(tree):
    """For each block what is known about the storage at its end: (load or tload, slot) -> a word that was read there or written, the last
    call, and what was written since. And the words for slots without a change since a call: (load or tload, slot, call) -> word."""
    at, words = {id(tree): ({}, None, frozenset())}, {}
    for b in forward(tree):
        now, call, written = at[id(b)]
        now = dict(now)
        for x in b.steps:
            if x[0] in WRITES:
                k = "load" if x[0] == "store" else "tload"
                now = {s: v for s, v in now.items() if s[0] != k or not related(s[1], x[2])} | {(k, x[2]): x[3]}
                written |= {(k, x[2])}
            elif changes(x):
                now, call, written = {}, x[2], frozenset()
            elif x[0] == "read" and x[2][0] in LOADS:
                now.setdefault((x[2][0], x[2][2]), x[2])
                if untouched(x[2][0], x[2][2], written):
                    words.setdefault((x[2][0], x[2][2], call), x[2])
        at[id(b)] = now, call, written
        for x in ways(b):
            old = at.get(id(x))
            at[id(x)] = ({k: v for k, v in old[0].items() if now.get(k) == v}, call, old[2] | written) if old else at[id(b)]
    return at, words


def untouched(kind, slot, written):
    return not any(k == kind and related(slot, s) for k, s in written)


def depth(b):
    """The number of words on the stack at the beginning."""
    return sum(isinstance(k, int) for k, _ in b.begin)


class Meet:
    def __init__(self, tree, count, names):
        self.count, self.names, self.done, self.chains, self.failing, self.spent = count, names, {}, {}, {}, 0
        self.holds, self.words = holds(tree)
        self.simple = {}        # id -> (a block whose ways meet, the block before that)
        self.tree = self.settled(self.go(tree))

    def go(self, b):
        """The block with everything behind it."""
        if id(b) not in self.done:
            out = copy(b, self.go)
            self.done[id(b)] = b, self.meeting(out, self.holds[id(b)]) if out.end[0] == "if" else out     # B stays alive, so its id stays its own
        return self.done[id(b)][1]

    def fails(self, b):
        if id(b) not in self.failing:
            self.failing[id(b)] = b, all(self.fails(x) for x in ways(b)) if ways(b) else b.end[0] in ("revert", "invalid")
        return self.failing[id(b)][1]

    def chain(self, b):
        """The blocks through which every way from B on goes that does not fail, with B itself."""
        if id(b) not in self.chains:
            e, x = b.end, []
            if e[0] == "join":
                x = self.chain(e[1])
            elif e[0] == "if":
                yes, no = (None if self.fails(x) else self.chain(x) for x in e[2:4])
                x = yes if no is None else no if yes is None else [y for y in yes if any(y is z for z in no)]
            self.chains[id(b)] = b, [b, *(x or ())]
        return self.chains[id(b)][1]

    def meeting(self, b, holds):
        """B, whose ways meet if they can. HOLDS is what the storage is known to have at its end."""
        c, yes, no = b.end[1:4]
        if self.fails(yes) or self.fails(no):
            return b
        left, right = self.chain(yes), self.chain(no)
        there = next((x for x in left if any(x is y for y in right)), None)

        def until(xs):
            return xs[:next((i+1 for i, x in enumerate(xs) if x is there), len(xs))]
        for x in until(left):
            for y in until(right):
                if x.pc == y.pc and depth(x) == depth(y) and (one := self.prefix(yes, x)) and (two := self.prefix(no, y)):
                    if x is y and [z[2:] for z in one[0]] == [z[2:] for z in two[0]]:
                        return b        # they meet already
                    try:
                        new = Pair(self, c, x, y, one, two, holds)
                    except Several:
                        continue
                    if new.lets and lengths(c):
                        continue
                    simple = not new.used and self.plain(x) and self.plain(y)
                    new = new.block
                    out = Block(b.pc, b.steps, ("if", c, self.until(yes, x, new), self.until(no, y, new), *b.end[4:]), b.gas, b.size, b.last, b.asked, begin=b.begin)
                    if simple:
                        self.simple[id(out)] = out, b
                    return out
        return b

    def settled(self, tree):
        """The tree without the places that no other one needs, where `if c { a = 5 }` says it better than `a = if c then 5 else a`."""
        done = {}

        def go(b):
            if id(b) not in done:
                done[id(b)] = b, copy(self.simple[id(b)][1] if id(b) in self.simple else b, go)
            return done[id(b)][1]
        return go(tree)

    def prefix(self, b, place):
        """What every way from B to PLACE writes, reads and gives a name, or None if only some of them write, or somebody is called.
        A block that begins with "meet" says itself what its ways have written."""
        writes, reads, lets, path = [], [], [], list(itertools.takewhile(lambda x: x is not place, self.chain(b)))
        for y in (y for x in path for y in x.steps):
            if y[0] in ("call", "create"):
                return None
            if y[0] in WRITES:
                writes.append(y)
            elif y[0] == "let":
                lets.append(y)
            elif y[0] == "read" and y[2][0] in LOADS and not any(related(y[2][2], z[2]) for z in writes):
                reads.append(y[2])
        for x, to in zip(path, [*path[1:], place]):
            all_ = to.steps[:1] == [("meet",)]
            todo, seen = ways(x), {id(to)}
            while todo:
                x = todo.pop()
                if id(x) not in seen and not self.fails(x):
                    seen.add(id(x))
                    if any(y[0] in ("call", "create") or y[0] in WRITES and not all_ for y in x.steps):
                        return None
                    todo += ways(x)
        return writes, reads, lets

    def plain(self, b):
        """Whether nothing behind B has two ways that do not fail."""
        while True:
            to = [x for x in ways(b) if not self.fails(x)]
            if len(to) != 1:
                return not to
            b = to[0]

    @staticmethod
    def until(b, place, new):
        """The tree from B on with NEW in place of the block PLACE."""
        done = {id(place): Block(place.pc, [], ("join", new), 0, place.size, place.pc)}

        def go(b):
            if id(b) not in done:
                done[id(b)] = copy(b, go)
            return done[id(b)]
        return go(b)


# --- Two blocks ------------------------------------------------------------------------

def kind(x):
    return x and ("read" if x[0] == "read" and x[2][0] in LOOKS else "write" if x[0] in WRITES else "name" if x[0] in ("let", "meet") else "other")


def forms(c):
    """The ways to write a test. That X + Z leaves the words is `X + Z < X` as well as `2^256 - 1 - Z < X`."""
    if c[0] != "lt" or not isinstance(c[2], tuple):
        return [c]
    return [c, ("lt", term.add(c[2], term.add(term.MAX, c[1], -1)), c[2])]


def lengths(c):
    """Whether a condition is about something that no specification speaks of."""
    return isinstance(c, tuple) and (c[0] in ("replysize", "calldatasize", "returndatasize", "gas", "codesize") or any(map(lengths, c[1:])))


def alike(c, a, b):
    """The value that is A if C holds and B otherwise, if one of them is right for both: `x*y` for `y != 0` and 0 otherwise."""
    if c[0] == "eq":
        for x, y in ((c[1], c[2]), (c[2], c[1])):
            if isinstance(x, tuple) and swap(b, new := Names({x: y})) == swap(a, new):
                return b
    if isinstance(a, tuple) and swap(a, Names({c: 0})) == b:
        return a
    return None


class Pair:
    """One block for two that only differ in values. ONE and TWO are what `prefix` says about the ways to them, and HOLDS is what the
    storage has where these ways begin."""

    def __init__(self, owner, c, x, y, one, two, holds):
        self.owner, self.c, self.new, self.holds = owner, c, {}, holds
        self.before = {z[1]: z for z in (*one[2], *two[2])}
        self.named = dict(self.before)
        # The same places of the stack and the memory have the values that belong to each other.
        there = dict(y.begin)
        pairs = [(a, there[k]) for k, a in x.begin if there.get(k, a) != a]
        x, y = (Block(b.pc, [*w, *b.steps], b.end, b.gas, b.size, b.last, b.asked) if w else b for b, (w, _, _) in ((x, one), (y, two)))
        self.different, self.lets, self.rank, self.keep = {}, [], {}, [x, y]
        self.used = False       # whether a value that is different matters for more than the content of its slot
        for self.writing in (False, True):      # the first time only collects what is different
            self.read = [{(r[0], r[2], None): r for r in reversed(reads)} | {(*k, None): v for k, v in holds[0].items()} for _, reads, _ in (one, two)]
            self.alias = Names(), Names({r: self.read[0][k] for k, r in self.read[1].items() if self.read[0].get(k, r) != r})
            self.joined = {}        # (side, id of a block that begins with "meet") -> the block for both
            self.behind, self.same, self.blocks, self.across, self.unclear, self.twins = {}, {}, {}, (Names(), Names()), set(), set()
            self.common = Names(), Names()      # for each way the names that it shares now, instead of its own ones
            for p in pairs:
                self.belong(*p)
            rest = self.together(x, y, ({}, {}), None)
            if not self.writing:
                self.rank = {k: i for i, k in enumerate(sorted(dict.fromkeys((*self.different, *pairs)), key=lambda k: (len(repr(k)), repr(k))))}
                if sum(self.split(k) is None for k in self.different) > NAMES:
                    raise Several
        if len(self.lets) > NAMES:
            raise Several
        first = self.needed(rest)
        self.block = Block(rest.pc, [("meet",), *self.placed(first, rest)], rest.end, rest.gas, rest.size, rest.last, rest.asked)

    def belong(self, a, b):
        """A is in one way what B is in the other one."""
        self.twins.add((a, b))
        for i, (x, y) in enumerate(((a, b), (b, a))):
            if isinstance(x, tuple) and (i, x) not in self.unclear and self.across[i].get(x, y) != y:
                self.unclear.add((i, x))
                self.across[i][x] = x       # it is two things there
            elif isinstance(x, tuple) and (i, x) not in self.unclear and x != y:
                self.across[i][x] = y

    def placed(self, first, rest):
        """The steps of REST with the values that the ways leave. One that needs what this block reads behind a write, what a call
        answers or what has a name only here, stands behind that."""
        steps = [x for x in rest.steps if x not in first]
        if not self.lets:
            return [*first, *steps]

        def brings(x):
            return x[2:3] if x[0] == "read" else (("call", x[2][1]),) if x[0] == "call" else (("left", x[1]),) if x[0] == "let" else ()
        late = {y for b in nodes(rest) for x in b.steps if x not in first for y in brings(x) if b is rest or x[0] != "read"} | {*self.behind.values()}
        numbers, words, known = {y[1] for y in late if y[0] == "call"}, {y for y in late if y[0] != "call"}, {y for x in first for y in brings(x)}
        todo = [(x, {("call", n) for n in asks(x[2]) & numbers} | {w for w in words if mentions(x[2], {w})}) for x in self.lets]
        out = [*first]
        for x in [None, *steps]:
            if x is not None:
                if any(mentions(x[2:], {("left", y[1])}) for y, _ in todo):       # it is used before it can be known
                    raise Several
                out.append(x)
                known.update(brings(x))
            while ready := [z for z in todo if z[1] <= known and not any(mentions(z[0][2], {("left", y[0][1])}) for y in todo if y is not z)]:
                out += [y for y, _ in ready]
                todo = [z for z in todo if z not in ready]
        if todo:
            raise Several
        return out

    def needed(self, rest):
        """The names from in front of the block, and what the values in front of it need, each one after those that it needs itself."""
        found, seen, todo = {}, set(), [(self.named, x) for x in self.lets] + [(self.before, x) for x in (*rest.steps, *rest.end[1:])]
        while todo:
            names, x = todo.pop()
            if isinstance(x, tuple) and x[:1] == ("left",):
                if x[1] in names and x[1] not in found:
                    found[x[1]] = names[x[1]]
                    todo.append((self.named, found[x[1]][2]))
            elif isinstance(x, (tuple, list)):
                todo += [(names, y) for y in x]
            elif isinstance(x, Block) and id(x) not in seen:
                seen.add(id(x))
                todo += [(names, y) for y in (*x.steps, *x.end[1:])]
        out, left = [], list(found.values())
        while left:
            out.append(next((x for x in left if not any(mentions(x[2], {("left", y[1])}) for y in left if y is not x)), left[0]))
            left.remove(out[-1])
        return out

    def old(self, x, side):
        """X with the names that the words have already."""
        return swap(x, self.alias[side]) if self.alias[side] else x

    def together(self, x, y, state, call):
        """STATE is what the two ways have written since the condition or since CALL, the last one that let others in."""
        if x is y and state[0] == state[1] and not any(self.alias):
            return x
        # What was written matters behind it, except where both say it again.
        said = x.steps[:1] == y.steps[:1] == [("meet",)]
        if (key := (id(x), id(y), None if said else frozenset((k, v, state[1][k]) for k, v in state[0].items()), call)) in self.blocks:
            return self.blocks[key]
        if len(self.blocks) > MOST or self.owner.spent > ALL:
            raise Several
        self.owner.spent += 1
        # A join that both have stays one, since other ways can lead there too. Others do not matter.
        lines = [[z] for z in (x, y)]
        for line in lines:
            while line[-1].end[0] == "join":
                line.append(line[-1].end[1])
        stop = next(((i, j) for i, z in enumerate(lines[0][1:], 1) for j, w in enumerate(lines[1][1:], 1) if z.pc == w.pc), (None, None))
        lines = [line[:i] for line, i in zip(lines, stop)]
        steps, asked, last = [[s for z in line for s in z.steps] for line in lines], [[s for z in line for s in z.asked] for line in lines], [line[-1] for line in lines]
        e, f = last[0].end, last[1].end

        def extra(i):
            """What the other way knows about the last test of this one, if it does not make it."""
            c, d = (self.old(z[1], k) if z[0] == "if" else None for k, z in enumerate((e, f)))
            if c == d or (c, d)[i] is None:
                return None
            if (known := next((bool(z[2]) for z in asked[1-i] if z[0] == "fact" and self.old(z[1], 1-i) == (c, d)[i]), None)) is not None:
                return known, False
            if isinstance(n := swap((e, f)[i][1], self.across[i]), int):       # other values decide it there
                return bool(n), True
            return None
        out = self.blocks[key] = Block(x.pc, [], (), x.gas, x.size, last[0].last, asked[0]+asked[1])
        for i, line in enumerate(lines):
            for z in line:
                if z.steps[:1] == [("meet",)]:
                    self.joined.setdefault((i, id(z)), out)
                if any(kind(s) not in ("read", "name") for s in z.steps):
                    break
        out.steps, at, state, call = self.steps(*steps, state, call, extra)
        rest = []
        for line, i in zip(lines, at):      # it keeps its joins, and what was known in front of it
            known = []
            while line[1:] and i > len(line[0].steps):
                i -= len(line[0].steps)
                known += line.pop(0).asked
            z = line[0]
            rest.append(Block(z.pc, z.steps[i:], z.end, 0, z.size, z.last, known+z.asked))
        self.keep += rest       # their ids stay their own
        for i in range(2):
            if at[i] == len(steps[i]) and (known := extra(i)) is not None:
                known, differs = known
                yes, no = last[i].end[2:4]
                go = yes if known else no
                both = self.together(*((go, rest[1]) if i == 0 else (rest[0], go)), state, call)
                test = self.shared(last[i].end[1], i) if differs else self.old(last[i].end[1], i)
                out.end = "if", test, both if known else self.alone(yes, i), self.alone(no, i) if known else both, *last[i].end[4:]
                out.end = ended(out.end)
                return out
        if at != [len(z) for z in steps] or e[0] != f[0] or len(e) != len(f):
            raise Several
        if e[0] == "if":
            a, b, *turned = self.tests(e[1], f[1])
            c = self.term(a, b)
            if isinstance(c, int):
                raise Several
            ones, others = (z[3:1:-1] if t else z[2:4] for z, t in zip((e, f), turned))
            out.end = "if", c, *(self.together(x, y, state, call) for x, y in zip(ones, others)), *e[4:]
        elif e[0] == "join":
            out.end = "join", self.together(e[1], f[1], state, call)
        elif e[0] in ("return", "revert"):
            out.end = e[0], self.pieces(e[1], f[1])
        elif e[0] in ("loop", "again"):
            raise Several
        else:
            out.end = e[0], *(self.any(a, b) for a, b in zip(e[1:], f[1:]))
        return out

    def shared(self, x, side):
        """The test X of one way for both: where the other way has another value, the common name stands for both. So the other way
        gets the answer that its own value gives."""
        there, used = self.across[side], {}

        class Used(Names):
            def __getitem__(self, k):
                return used.setdefault(k, there[k])
        swap(x, Used(there))
        if not self.writing:
            for a, b in used.items():
                self.term(*((a, b) if side == 0 else (b, a)))
            return self.old(x, side)
        out = self.old(swap(x, Names({a: self.term(*((a, b) if side == 0 else (b, a))) for a, b in used.items()})), side)
        if isinstance(out, int):
            raise Several
        return out

    def tests(self, a, b):
        """Two tests in one form, and for each one whether it had to be turned around for that. With a number in it a test can look
        different: `9 < x` is `not x < 10`."""
        if a[0] == b[0] == "lt" and all(isinstance(z[2], int) and z[2] for z in (a, b)) and a[2] != b[2]:
            x, y = a[2], b[2]
            if (x, y) not in self.twins and (x-1, y-1) in self.twins:
                return ("lt", x-1, a[1]), ("lt", y-1, b[1]), True, True
        for i, (x, y) in enumerate(((a, b), (b, a))):
            if y[0] not in PLAIN:
                continue
            z = (y[0], *(swap(t, self.across[1-i]) for t in y[1:]))        # Y with the values of the other way
            n = term.op(*z)
            if n == x:
                break
            if n == term.op("iszero", x):
                return (z, y, True, False) if i == 0 else (y, z, False, True)
            if isinstance(n, tuple) and x[0] == n[0] == "lt" and any(x[1] == m[2] and x[2] == term.add(m[1], 1) for m in forms(n)):
                w = "lt", term.add(x[2], 1, -1), x[1]
                return (w, y, True, False) if i == 0 else (y, w, False, True)
        return a, b, False, False

    def alone(self, b, side):
        """What only one way can reach. A place where its own ways meet can be there for both already."""
        done = {}

        def go(b):
            if (side, id(b)) in self.joined:
                return self.joined[side, id(b)]
            if id(b) not in done:
                done[id(b)] = Block(b.pc, [self.old(x, side) for x in b.steps], ended(tuple(go(x) if isinstance(x, Block) else self.old(x, side) for x in b.end)),
                                    b.gas, b.size, b.last, b.asked)
            return done[id(b)]
        return go(b)

    def steps(self, xs, ys, state, call, extra):
        """Both lists of steps as one, how far each one went, and the state then. A read is no difference, and what only one way writes,
        the other one writes as it is. A list ends early if the other way makes a test in front that it does not make: see `extra`."""
        out, at, both, state = [], [0, 0], (xs, ys), (dict(state[0]), dict(state[1]))

        def head(side):
            return both[side][at[side]] if at[side] < len(both[side]) else None

        def read(x, side):
            """The read X, with the name that the word has already if it was read or written before."""
            r = x[2]
            if x[3:]:       # a value from before the condition, under its name
                out.append(self.old(x, side))
                return
            if r[0] not in LOADS:
                if r not in [z[2] for z in out if z[0] == "read"]:
                    out.append(x)
                return
            k = r[0], self.old(r[2], side), call
            touched = tuple(s for s in state[side] if s[0] == ("store" if r[0] == "load" else "tstore") and related(k[1], s[1]))
            if touched:     # both ways have written the same slots so far, so what they read now has one name
                k = *k, tuple((s, state[0][s], state[1][s]) for s in touched)
                new, known = k not in self.behind, self.behind.setdefault(k, (*r[:2], k[1]))
            else:
                known = self.read[side].get(k) or self.read[1-side].get(k)
                new, known = known is None, known or (*r[:2], k[1])
                self.read[side][k] = known
            if new or touched and known not in [z[2] for z in out if z[0] == "read"]:
                out.append((*x[:2], known))
            if (z := ("store" if r[0] == "load" else "tstore", k[1])) in state[side]:
                self.belong(*((r, state[1][z]) if side == 0 else (state[0][z], r)))
            if known != r:
                self.alias[side][r] = known

        def write(x, side):
            """A write that only one way has here."""
            k = x[0], self.old(x[2], side)
            mine, other = self.old(x[3], side), state[1-side].get(k)
            if other is None:
                r = "load" if x[0] == "store" else "tload", k[1], call
                touched = any(s[0] == k[0] and related(k[1], s[1]) for s in state[side])
                other = None if touched else self.read[1-side].get(r) or self.read[side].get(r)
                if other is None:
                    if k not in self.new:
                        self.new[k] = word = r[0], next(self.owner.count), k[1]
                        if not touched and (call or untouched(*r[:2], self.holds[2])):
                            self.new[k] = self.owner.words.setdefault((*r[:2], call or self.holds[1]), word)
                    other = self.new[k]
                    out.append(("read", x[1], other, "before"))
            state[side][k], state[1-side][k] = mine, other
            out.append((x[0], x[1], k[1], self.content(mine, other) if side == 0 else self.content(other, mine)))

        def later(x, side):
            """Whether the other way writes the slot of X too, further on."""
            return any(z[0] == x[0] and self.old(z[2], 1-side) == self.old(x[2], side) for z in both[1-side][at[1-side]:])

        def soon(side):
            """Whether this way writes something alone before anything else happens."""
            for z in both[side][at[side]:]:
                if kind(z) == "other":
                    return False
                if kind(z) == "write" and not later(z, side):
                    return True
            return False
        while True:
            x, y = head(0), head(1)
            if ("meet",) in (x, y) and not out:     # what the other one has written is in STATE
                out.append(("meet",))
            if kind(x) == kind(y) == "name" and x[0] == y[0] == "let":
                try:
                    out.append(self.step(x, y))
                    at[0], at[1] = at[0]+1, at[1]+1
                    continue
                except Several:
                    pass
            if x == y == ("meet",):
                at[0], at[1] = at[0]+1, at[1]+1
                continue
            if "name" in (kind(x), kind(y)):        # a name is no difference
                side = 0 if kind(x) == "name" else 1
                if (z := head(side))[0] == "let":
                    out.append(self.let(z, side))
                    self.named[out[-1][1]] = out[-1]
            elif "read" in (kind(x), kind(y)):
                # What only one way writes comes before what the other one reads next, so that both read behind the same writes.
                side = 0 if kind(x) == "read" and not (kind(y) in ("read", "write") and soon(1)) else 1
                if kind(head(side)) == "read":
                    read(head(side), side)
                else:
                    write(head(side), side)
            elif x is None and y is None or x is None and extra(0) is not None or y is None and extra(1) is not None:
                return out, at, state, call
            elif kind(x) == kind(y) == "write" and x[0] == y[0] and (k := self.old(x[2], 0)) == self.old(y[2], 1):
                a, b = self.old(x[3], 0), self.old(y[3], 1)
                state[0][x[0], k], state[1][x[0], k] = a, b
                out.append((x[0], x[1], k, self.content(a, b)))
                at[0], at[1] = at[0]+1, at[1]+1
                continue
            elif "write" in (kind(x), kind(y)):
                side = 1 if kind(x) != "write" or kind(y) == "write" and later(x, 0) and not later(y, 1) else 0
                write(head(side), side)
            elif x is None or y is None:
                raise Several
            else:
                out.append(self.step(self.old(x, 0), self.old(y, 1)))
                if changes(out[-1]):
                    state, call = ({}, {}), out[-1][2]
                at[0], at[1] = at[0]+1, at[1]+1
                continue
            at[side] += 1

    def let(self, x, side):
        """A name of one way, whose value can have got other words."""
        e = value(x[2], self.alias[side])
        if e == x[2]:
            return x
        new = self.name(e)
        self.alias[side]["left", x[1]] = new
        return "let", new[1], e, x[3]

    def step(self, x, y):
        if x[0] != y[0] or len(x) != len(y):
            raise Several
        if x[0] == "let":
            if (x[2] is None) != (y[2] is None):
                raise Several
            if x[1] == y[1]:
                return x
            e = None if x[2] is None else self.expression(x[2], y[2])
            n = 0 if not self.writing else next(self.owner.count) if e is None else self.name(e)[1]
            self.same[("left", x[1]), ("left", y[1])] = "left", n
            if self.writing:
                self.common[0]["left", x[1]] = self.common[1]["left", y[1]] = "left", n
            self.belong(("left", x[1]), ("left", y[1]))
            return "let", n, e, x[3]
        if x[0] == "fails":
            return x
        if x[0] == "log":
            if len(x[2]) != len(y[2]):
                raise Several
            return x[0], x[1], tuple(self.term(a, b) for a, b in zip(x[2], y[2])), self.pieces(x[3], y[3])
        return x[0], x[1], *(self.any(a, b) for a, b in zip(x[2:], y[2:]))

    def expression(self, a, b):
        """Two expressions of a let."""
        a, b = self.old(a, 0), self.old(b, 1)
        if a == b:
            return a
        if isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0] and len(a) == len(b) and (a[0] in EXACT or a[0] in ("max", "min", "either")):
            return a[0], *(self.expression(x, y) for x, y in zip(a[1:], b[1:]))
        if any(isinstance(x, tuple) and (x[0] in EXACT or x[0] in ("max", "min", "either")) for x in (a, b)):
            raise Several
        return self.term(a, b)

    def any(self, a, b):
        a, b = self.old(a, 0), self.old(b, 1)
        if a == b:
            return a
        if isinstance(a, (tuple, list)) and isinstance(b, (tuple, list)) and not (a and isinstance(a[0], str) and b and isinstance(b[0], str)):
            return self.pieces(a, b)
        if a is None or b is None or isinstance(a, (str, bytes)) or isinstance(b, (str, bytes)):
            raise Several
        return self.term(a, b)

    def pieces(self, a, b):
        """Two contents of a part of the memory."""
        a, b = self.old(a, 0), self.old(b, 1)
        if a == b:
            return a
        a, b = self.words(a), self.words(b)
        if len(a) != len(b):
            raise Several
        out = []
        for p, q in zip(a, b):
            if p == q:
                out.append(p)
            elif isinstance(p, tuple) and isinstance(q, tuple) and p[0] == q[0] == "word" and p[2:] == q[2:]:
                out.append(("word", self.term(p[1], q[1]), *p[2:]))
            else:
                raise Several
        return tuple(out)

    @staticmethod
    def words(pieces):
        """The pieces with constants cut into words, as far as they stand where a word begins."""
        out = []
        for p in pieces:
            if isinstance(p, bytes):
                k = len(p) % 32
                out += [p[:k]] if k else []
                out += [("word", int.from_bytes(p[i:i+32], "big"), 0, 32) for i in range(k, len(p), 32)]
            else:
                out.append(p)
        return out

    # Values

    def content(self, a, b):
        """What a slot gets."""
        used = self.used
        out = self.term(a, b)
        self.used = used
        return out

    def name(self, e):
        return "left", self.owner.names.setdefault(e, next(self.owner.count))

    def term(self, a, b):
        a, b = self.old(a, 0), self.old(b, 1)
        if a == b:
            return a
        if (a, b) in self.same:
            return self.same[a, b]
        self.used = True
        if not self.writing:
            self.different[a, b] = True
            return a
        new = self.split((a, b))
        if new is None:
            e = "either", self.c, swap(a, self.common[0]), swap(b, self.common[1])
            new = self.name(e)
            self.lets.append(("let", new[1], e, ""))
        self.same[a, b] = new
        return new

    def split(self, pair, below=None):
        """The term made of shorter ones, if each difference in it is a value of its own elsewhere, and BELOW a rank. Otherwise None."""
        a, b = pair
        if pair in self.same:
            return self.same[pair]
        if (z := alike(self.c, a, b)) is not None:
            return z
        rank = min(self.rank.get(pair, len(self.rank)), len(self.rank) if below is None else below)

        def known(x, y):
            return self.rank.get((x, y), rank) < rank

        def part(x, y):
            if x == y:
                return x
            if known(x, y):
                return self.term(x, y) if self.writing else x
            return self.split((x, y), rank) if (x, y) != pair and (x, y) not in self.rank else None
        if any(isinstance(z, tuple) and z[0] == "sum" for z in pair) or isinstance(a, int) and isinstance(b, int):
            shared, x, y = common(a, b)
            if (x, y) != pair and (new := part(x, y)) is not None:
                return term.add(shared, new)
            numbers = [z for z in self.rank if known(*z) and all(isinstance(w, int) or w[0] not in term.TRUTH for w in z)]
            for sign, (k, m) in itertools.product((1, -1), numbers):        # as far apart as two values that are there
                if term.add(a, b, -1) == term.scale(term.add(k, m, -1), sign):
                    return term.add(a, term.add(self.term(k, m), k, -1), sign) if self.writing else a
            for sign, (k, m) in itertools.product((1, -1), numbers):        # the sum of two values that are there, or their difference
                if known(*(rest := (term.add(x, k, -sign), term.add(y, m, -sign)))):
                    return term.add(shared, term.add(self.term(*rest), self.term(k, m), sign)) if self.writing else a
            return None
        if isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0] and len(a) == len(b) and a[0] in (*term.TRUTH, "mul", "div", "mod", "and", "or", "shr", "shl"):
            for x, y in itertools.product(forms(a), forms(b)):
                new = [part(z, w) for z, w in zip(x[1:], y[1:])]
                if None not in new:
                    return term.op(a[0], *new)
        return None
