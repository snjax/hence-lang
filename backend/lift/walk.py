"""Follow the code of others path by path, with terms instead of words.

One walk belongs to one selector, so the comparisons of a dispatcher and its tables are plain numbers. The result is a tree
of blocks. A block has steps with an effect or an unknown result, and one end:

    ("if", condition, Block, Block)     the first one if the condition is not zero
    ("return", pieces) ("revert", pieces) ("stop",) ("invalid",)
    ("loop", Head, Block, Arrival)      an arrival at a loop from outside, and its body with everything behind it
    ("again", Head, values)             back to the head, with the new values of what varies
    ("join", Block)                     goes on in a block that other paths reach too

Two paths join where they arrive with the same stack, the same memory and the same storage, and where no condition behind this
place comes out differently because of what only one of them knows.

A loop is a place that a path reaches twice in the same context, with a branch in between that could have gone both ways. If
constants alone end it, such as three rounds over three coins, the path goes through its rounds one by one and it is no head.
The context is the list of all numbers on the stack that are jump targets, so a function that is called from two places is
walked twice. What differs between the rounds is found by walking again until nothing new differs.
"""
import sys
from dataclasses import dataclass, field

from ..core.evm import OPS, hash_words, keccak
from . import term
from .memory import Memory, apart, size, tidy, without, word
from .term import MAX, WORD, op

sys.setrecursionlimit(40000)

# What our own backend never emits: name -> (byte, takes, gives, gas)
MORE = {"sdiv": (0x05, 2, 1, 5), "smod": (0x07, 2, 1, 5), "addmod": (0x08, 3, 1, 8), "exp": (0x0a, 2, 1, 10), "signextend": (0x0b, 2, 1, 5),
        "sar": (0x1d, 2, 1, 3), "origin": (0x32, 0, 1, 2), "gasprice": (0x3a, 0, 1, 2), "extcodecopy": (0x3c, 4, 0, 2600),
        "extcodehash": (0x3f, 1, 1, 2600), "blockhash": (0x40, 1, 1, 20), "coinbase": (0x41, 0, 1, 2), "number": (0x43, 0, 1, 2),
        "prevrandao": (0x44, 0, 1, 2), "gaslimit": (0x45, 0, 1, 2), "chainid": (0x46, 0, 1, 2), "basefee": (0x48, 0, 1, 2),
        "blobhash": (0x49, 1, 1, 3), "blobbasefee": (0x4a, 0, 1, 2), "mstore8": (0x53, 2, 0, 3), "pc": (0x58, 0, 1, 2),
        "msize": (0x59, 0, 1, 2), "callcode": (0xf2, 7, 1, 2600), "delegatecall": (0xf4, 6, 1, 2600), "create2": (0xf5, 4, 1, 32000),
        "selfdestruct": (0xff, 1, 0, 5000)}
CODES = {v[0]: (k, *v[1:]) for k, v in (OPS | MORE).items()}
PLAIN = {"add", "sub", "mul", "div", "sdiv", "mod", "smod", "addmod", "mulmod", "exp", "signextend", "lt", "gt", "slt", "sgt", "eq",
         "iszero", "and", "or", "xor", "not", "byte", "shl", "shr", "sar"}
FACTS = {"caller", "callvalue", "self", "timestamp", "origin", "gasprice", "coinbase", "number", "prevrandao", "gaslimit", "chainid", "basefee",
         "blobbasefee"}
CALLS = {"call": True, "callcode": True, "delegatecall": False, "staticcall": False}    # whether it has a value
STEPS = 1_000_000
ROUNDS = 300    # a loop with more rounds is a head, also if constants end it
CHOICES = 8     # and one with more rounds, if each has a choice: every round would double the paths or add one that leaves
PASSES = 400    # and one with more rounds that all paths together pass more often
PROBE = 20_000  # and one whose end is not in sight after so many steps


class Lost(Exception):
    """The walk cannot go on. `pc` is the place."""
    def __init__(self, pc, why):
        super().__init__(f"pc {pc}: {why}")
        self.pc, self.why = pc, why


class Restart(Exception):
    pass


class Spent(Exception):
    """No amount of gas pays for this memory."""


@dataclass
class Head:
    """A loop. `stack` and `memory` are the places whose content varies, `start` their first contents."""
    pc: int
    context: tuple
    number: int
    stack: set = field(default_factory=set)
    memory: set = field(default_factory=set)
    depth: int = 0
    start: dict = field(default_factory=dict)

    @property
    def places(self):
        return [("stack", i) for i in sorted(self.stack)] + [("memory", *m) for m in sorted(self.memory, key=repr)]

    def name(self, place):
        return "phi", self.number, self.places.index(place)


@dataclass
class Arrival:
    """What a path brings to a loop: the values of the varying places, and all words of the stack and the memory."""
    values: tuple
    stack: tuple
    memory: Memory


@dataclass
class Block:
    pc: int
    steps: list = field(default_factory=list)
    end: tuple = ()
    gas: int = 0
    size: int = 0       # the memory that the block needs, if it is known
    last: int = 0       # the pc of the instruction at its end
    asked: list = field(default_factory=list, repr=False)       # what was known here and made a difference: conditions, values of slots, what was warm
    marks: list = field(default_factory=list, repr=False)       # the jump targets inside, where another path may join
    done: bool = False
    free: bool = False  # whether it copies, hashes or logs data of a length that nobody knows, so its gas has no bound
    begin: tuple = ()   # for meet.py: ((place in the stack or the memory, its word), ...) at the beginning
    again: object = field(default=None, repr=False, compare=False)      # for the first block: a function of TEXTS and OLDS that walks the method again


@dataclass
class Mark:
    """A jump target inside of a block: what the path had there, and how much of the block came before."""
    state: object
    block: Block
    steps: int
    asked: int
    gas: int
    apart: object = None    # where in the memory the last path differed that did not join here


@dataclass
class State:
    pc: int
    stack: list
    memory: Memory
    facts: dict             # condition -> bool
    least: int = 0          # bytes of calldata, at least
    stored: list = field(default_factory=list)      # (transient, slot, value) written on this path, the last one first
    warm: frozenset = frozenset()
    seen: dict = field(default_factory=dict)        # context -> forks so far, and the number of loops that the path was in
    open: dict = field(default_factory=dict)        # context -> the state at a head
    forks: int = 0
    reply: tuple = None     # the last call, or None
    narrow: dict = field(default_factory=dict)      # word -> its number of bits, where the code has tested it
    times: dict = field(default_factory=dict)       # pc -> how many words the path has got there from the chain

    def copy(self, pc):
        return State(pc, list(self.stack), self.memory.copy(), dict(self.facts), self.least, list(self.stored), self.warm, dict(self.seen),
                     dict(self.open), self.forks, self.reply, dict(self.narrow), dict(self.times))


def nodes(b):
    """All blocks from here on, each one once, the ways of a condition in their order."""
    todo, seen = [b], set()
    while todo:
        b = todo.pop()
        if id(b) not in seen:
            seen.add(id(b))
            yield b
            todo += [x for x in reversed(b.end) if isinstance(x, Block)]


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


def destinations(code):
    out, pc = set(), 0
    while pc < len(code):
        if code[pc] == 0x5b:
            out.add(pc)
        pc += 1 + max(0, code[pc]-0x5f if code[pc] <= 0x7f else 0)
    return out


class Label(int):
    """A jump target that the code has put on the stack for later, such as the place where a function goes back to. A place in the memory can be the
    same number, but it is computed or written with another width."""


def labels(code):
    """The width with which a compiler writes its jump targets, or 0."""
    dests, seen, pc = destinations(code), {}, 0
    while pc < len(code):
        size = code[pc]-0x5f if 0x60 <= code[pc] <= 0x7f else 0
        if size and code[pc+1+size:pc+2+size] in (b"\x56", b"\x57") and int.from_bytes(code[pc+1:pc+1+size], "big") in dests:
            seen[size] = seen.get(size, 0)+1
        pc += 1+size
    return max(seen, key=seen.get, default=0)


def positive(c):
    """The condition without negations in front, and whether their number is odd."""
    odd = False
    while True:
        if c[0] == "iszero" and isinstance(c[1], tuple):
            c, odd = c[1], not odd
        elif c[0] in ("sum", "xor", "shr", "and") and (d := op("iszero", c)) != ("iszero", c):
            c, odd = d, not odd
        else:
            return c, odd


def related(a, b):
    """Whether two slots can be the same one: "no" for two different numbers, for a number and a hash, and for hashes of inputs that differ
    in their length or in a number."""
    def kind(x):
        if isinstance(x, int):
            return "number", x
        base, at = term.split(x)
        return ("hash", base[1:]) if base and base[0] == "hash" and abs(at) < 2**64 else ("any", None)
    (k, x), (m, y) = kind(a), kind(b)
    if k == m == "hash" and x != y:
        return len(x) == len(y) and not any(isinstance(i, int) and isinstance(j, int) and i != j for i, j in zip(x, y))
    return a == b or "any" in (k, m)


def common(states, times):
    """What STATES at the same place have in common: their constants. Every other word is a new one."""
    s = states[0].copy(states[0].pc)
    s.facts, s.stored, s.seen, s.open, s.narrow = {}, [], {}, {}, {}
    s.stack = [x if isinstance(x, int) and all(o.stack[i] == x for o in states) else ("some", times, i) for i, x in enumerate(s.stack)]
    for base, area in s.memory.areas.items():
        for at, x in area.items():
            same = all(o.memory.areas.get(base, {}).get(at) == x for o in states)
            if not (same and (isinstance(x, bytes) or x[0] == "word" and isinstance(x[1], int))):
                area[at] = "other", ("some", times, base, at), size(x)
    return s


SMALL = {hash_words(n): n for n in range(256)}


class Walk:
    def __init__(self, code, limit=STEPS, creation=False, fixed=None, still=None, texts=None, olds=None):
        """FIXED has the values that the constructor puts into the code, see `families.fixed`. With CREATION the code is that of a constructor. Its arguments stand behind it. They are named like those of a method,
        so the first one is the word of the calldata at 4."""
        self.code, self.dests, self.width, self.limit, self.creation = code, destinations(code), labels(code), limit, creation
        self.texts, self.olds = texts or {}, olds or {}     # words of the calldata and of the storage before the call that are given, see texts.py
        self.holes = {at: (n, k) for k, x in (fixed or {}).items() for at, n in x["places"]}
        self.behind = {x["behind"]: k for k, x in (fixed or {}).items() if x["behind"] is not None}
        self.still = still or {}        # slot -> its value, if only the constructor writes it and always the same number, see `families.still`
        self.used = False       # whether a run has read one of them
        self.reached = set()
        self.probes, self.literal, self.passes, self.marks = {}, {}, {}, {}
        self.counted = set()    # where the loops begin that constants end, over all runs

    def run(self, selector=None, data=True, brief=False):
        """The tree for a selector, for empty calldata without DATA, or for one to three bytes with BRIEF."""
        self.selector, self.data, self.heads, self.literal, self.passes = selector, data, {}, {}, {}
        known = {op("lt", ("calldatasize",), n): True for n in range(4, 1025)} if brief else {}
        while True:
            self.steps, self.names, self.probes, self.marks = 0, {}, {}, {}
            try:
                # A new contract has an empty storage. A loop or a call may change that, so nothing is known after them.
                empty = [(False, None, 0)] if self.creation else []
                return self.follow(State(0, [], Memory(), dict(known), int(brief) if brief or selector is None else 4, empty))
            except Restart:
                continue

    def fresh(self, s, b, kind, *more):
        """A word that only the chain knows. Its number belongs to the instruction and to how often the path has been there, so two
        paths that ask the same afterwards give it the same name."""
        n = s.times[s.pc] = s.times.get(s.pc, 0) + 1
        b.asked.append(("fresh", s.pc, n))
        return kind, self.names.setdefault((s.pc, n), len(self.names)+1), *more

    # Values

    def calldata(self, at):
        if at == 0 and self.selector is not None:
            return ("calldataload", 0)
        return 0 if not self.data else self.texts[at] if at in self.texts else ("calldataload", at)

    def settle(self, x):
        """The first word of the calldata has the selector on top."""
        if self.selector is None or isinstance(x, int):
            return x
        if x == ("shr", 224, ("calldataload", 0)):
            return self.selector
        if x[0] == "and" and x[2] == ("calldataload", 0) and x[1] == ((1 << 32)-1) << 224:
            return self.selector << 224
        if x[0] == "shr" and isinstance(x[1], int) and x[1] > 224 and x[2] == ("calldataload", 0):
            return self.selector >> (x[1]-224)
        if x[0] == "and" and isinstance(x[1], int) and isinstance(x[2], tuple) and x[2][0] == "shr" and x[2][2] == ("calldataload", 0) and x[2][1] >= 224:
            return x[1] & (self.selector >> (x[2][1]-224))
        return x

    def decide(self, s, c, b=None):
        """The condition C on this path: a number if it is known. The block B remembers that it was asked."""
        if isinstance(c, int):
            return int(c != 0)
        if c in s.facts:
            if b is not None:
                b.asked.append(("fact", c, s.facts[c]))
            return int(s.facts[c])
        # Vyper's CALLDATASIZE > 3 becomes a negated lower bound. The same length facts apply.
        if c[0] == "iszero":
            inner = self.decide(s, c[1], b)
            return None if inner is None else 1-inner
        if c[0] == "lt" and c[1] == ("calldatasize",) and isinstance(c[2], int):
            if not self.data:
                return int(0 < c[2])
            if c[2] <= s.least:
                return 0
        if c == ("calldatasize",):
            return 0 if not self.data else 1 if s.least else None
        return None

    def learn(self, s, c, truth):
        """What a branch says about the words. C is no negation, see `positive`."""
        s.facts[c] = truth
        s.facts[op("iszero", c)] = not truth
        if c[0] == "eq" and truth:
            for x, y in (c[1:], c[:0:-1]):
                if isinstance(x, tuple) and x[0] == "and" and x[2] == y and term.low(x[1]):
                    s.narrow[y] = min(s.narrow.get(y, 256), term.low(x[1]))
        if c[0] == "lt" and c[1] == ("calldatasize",) and isinstance(c[2], int) and not truth:
            s.least = max(s.least, c[2])

    # Loops

    def arrive(self, s, b):
        """At a jump target. Returns the end of the block if a loop begins or closes here."""
        context = s.pc, len(s.stack), tuple((i, x) for i, x in enumerate(reversed(s.stack)) if isinstance(x, Label))
        if context in self.probes:
            self.probes[context].append(s.copy(s.pc))
            b.end = "again", None, ()
            return True
        if self.probes and len(s.stack) < next(reversed(self.probes))[1]:   # what the loop keeps on the stack is gone, so this is behind it
            b.end = "again", None, ()
            return True
        if context not in s.open and not self.probes and self.join(s, b, context):
            return True
        if context in s.open:
            head = self.heads[context]
            self.compare(head, s.open[context], s)
            b.end = "again", head, tuple(self.at(s, p) for p in head.places)
            return True
        if context in self.heads:
            head = self.heads[context]
            head.start = {p: self.at(s, p) for p in head.places}
            t = s.copy(s.pc)
            for i in head.stack:
                t.stack[i] = head.name(("stack", i))
            for m in head.memory:
                t.memory.write(term.add(*m), [("word", head.name(("memory", *m)), 0, 32)])
            t.stored = []
            t.facts = {c: v for c, v in t.facts.items()}
            t.open[context] = t.copy(s.pc)
            head.depth = len(s.stack)
            here = Arrival(tuple(head.start.values()), tuple(s.stack), s.memory.copy())
            b.end = "loop", head, self.follow(t, skip=True), here
            return True
        inside = len(s.open)
        if context in s.seen:
            forks, inside = s.seen[context]
            s.open = dict(list(s.open.items())[:inside])    # the path has left the loops that it has entered since
            self.passes[context] = self.passes.get(context, 0) + 1
            if forks < s.forks and (not (n := self.ends(s, context)) or n > CHOICES and self.passes[context] > PASSES):
                self.heads[context] = Head(s.pc, context, len(self.heads))
                raise Restart
            if forks == s.forks:
                self.counted.add(s.pc)      # nothing but constants led back here
        s.seen[context] = s.forks, inside
        return False

    def join(self, s, b, context):
        """Goes on in a block that is there already, if another path came here in the same state."""
        key = context, tuple(s.stack)
        for m in self.marks.get(key, ()):
            o = m.state
            if m.block.done and o.reply == s.reply and o.least == s.least and o.narrow == s.narrow and self.alike(m, s):
                b.end = "join", self.split(m)
                return True
        m = Mark(s.copy(s.pc), b, len(b.steps), len(b.asked), b.gas)
        self.marks.setdefault(key, []).append(m)
        b.marks.append(m)
        return False

    @staticmethod
    def alike(m, s):
        """Whether what the two paths know makes no difference behind this place."""
        if m.apart:         # nearly always the same word as the last time, and there can be a hundred such marks
            base, at = m.apart
            if m.state.memory.areas.get(base, {}).get(at) != s.memory.areas.get(base, {}).get(at):
                return False
        old, dirty = m.state, m.state.memory.differences(s.memory)
        entries = dirty
        todo, seen = [(m.block, m.asked, dirty)], set()

        def differs(kind, x, v):
            if kind == "fact":
                return x in old.facts and s.facts.get(x) != v
            if kind == "fresh":     # another word of this path would have the same name
                return s.times.get(x, 0) >= v
            if kind == "warm":
                return x in old.warm and x not in s.warm
            here = Walk.cached(s, *x)
            if v is None:       # the block loads the slot, which says less than what this path has written there
                return here is not None and not (isinstance(here, tuple) and (here[0], here[-1]) == ("tload" if x[0] else "load", x[1]))
            return Walk.cached(old, *x) == v and here != v
        while todo:
            b, first, dirty = todo.pop()
            for kind, x, v in b.asked[first:]:
                if kind == "wrote":
                    dirty = without(dirty, *x, v)
                elif kind == "read":
                    for q, a, y in dirty:
                        if q == x[0] and (y is None or y > x[1]) and (v is None or a < v):
                            m.apart = next(((o, b) for o, b, c in entries if o == q and b <= a and (c is None or a < c)), None)
                            return False
                elif differs(kind, x, v):
                    return False
            if b.end[0] == "if" and b.end[1] in s.facts or b.end[0] == "loop" and b.end[1].context in s.open:
                return False
            if b.end[0] == "again" and (k := b.end[1].context) in old.open and old.open[k] is not s.open.get(k):
                return False
            for x in b.end:
                if isinstance(x, Block) and (id(x), dirty) not in seen:
                    seen.add((id(x), dirty))
                    todo.append((x, 0, dirty))
        return True

    @staticmethod
    def split(m):
        """The part of the block from this place on, as a block of its own."""
        b = m.block
        if b.end[0] == "join" and not b.steps[m.steps:] and b.gas == m.gas:
            return b.end[1]
        if not m.steps and not m.gas and not m.asked:
            return b
        c = Block(m.state.pc, b.steps[m.steps:], b.end, b.gas-m.gas, b.size, b.last, b.asked[m.asked:], done=True)
        b.steps, b.asked, b.gas, b.end = b.steps[:m.steps], b.asked[:m.asked], m.gas, ("join", c)
        later = [x for x in b.marks if (x.steps, x.asked, x.gas) >= (m.steps, m.asked, m.gas) and x is not m]
        first = (m.steps, m.asked, m.gas)
        moved = {id(x) for x in (m, *later)}
        b.marks = [x for x in b.marks if id(x) not in moved]
        for x in [m, *later]:
            x.block, x.steps, x.asked, x.gas = c, x.steps-first[0], x.asked-first[1], x.gas-first[2]
            c.marks.append(x)
        return c

    def ends(self, s, context):
        """After how many rounds constants alone end the loop, or 0. After each round only the constants are kept on which all ways back agree, so
        neither a word that doubles in each round nor a choice in each round makes this long."""
        if context not in self.literal:
            back, last, self.literal[context], start = [s], None, 0, self.steps
            for times in range(ROUNDS):
                t = common(back, times)
                kept = [x if isinstance(x, int) else None for x in t.stack], {
                    (b, at): x for b, area in t.memory.areas.items() for at, x in area.items() if x[0] != "other"}
                if kept == last:
                    break       # nothing that is known changes any more
                last = kept
                self.probes[context] = back = []
                try:
                    self.follow(t, skip=True)
                except Restart:
                    del self.literal[context]       # the probe has found out something else, and nothing about this loop
                    raise
                del self.probes[context]
                if not back:
                    self.literal[context] = times+1
                    self.counted.add(s.pc)
                    break
                if len(back) > PASSES or self.steps > start+PROBE or times >= CHOICES and any(x.forks > t.forks for x in back):
                    break
        return self.literal[context]

    @staticmethod
    def at(s, place):
        return s.stack[place[1]] if place[0] == "stack" else word(s.memory.read(term.add(place[1], place[2]), 32))

    def compare(self, head, first, now):
        """What a round changed has to be one of the varying places."""
        new = {i for i, (x, y) in enumerate(zip(first.stack, now.stack)) if x != y and i not in head.stack}
        places = set()
        for base in {*first.memory.areas, *now.memory.areas}:
            a, b = first.memory.areas.get(base, {}), now.memory.areas.get(base, {})
            for at in {*a, *b}:
                if a.get(at) != b.get(at):
                    n = size(b.get(at) or a[at])
                    places |= {(base, at+k) for k in range(0, n, 32)} if isinstance(n, int) and n <= 1024 else {(base, at)}
        places = {m for m in places if first.memory.read(term.add(*m), 32) != now.memory.read(term.add(*m), 32)} - head.memory
        # Scratch space is written before it is read. A word that the first round finds empty is no memory of the loop.
        places = {(b, at) for b, at in places if not (b == 0 and at < 64)}
        # The end of the used memory moves in each round, if a call can answer with any length. What a round has written behind the
        # old end belongs to no other round, so the end alone varies.
        places = {(b, at) for b, at in places if not any(x[:2] == ("phi", head.number) for x in term.parts(b))}
        for m in places:
            base, offset = term.split(self.at(first, ("memory", *m)))
            if len(places) > 1 and all(b == base and at >= offset for b, at in places-{m}):
                places = {m}
                break
        if new or places:
            head.stack |= new
            head.memory |= places
            raise Restart

    # Instructions

    def follow(self, s, skip=False):
        b = self.trace(s, Block(s.pc), skip)
        b.done = True
        return b

    def trace(self, s, b, skip):
        s.memory.notes = b.asked
        code = self.code
        while True:
            self.steps += 1
            if self.steps > self.limit:
                raise Lost(s.pc, "too many paths")
            pc = s.pc
            if pc in self.dests and not skip and self.arrive(s, b):
                return b
            skip = False
            b.last = pc
            self.reached.add(pc)
            o = code[pc] if pc < len(code) else 0
            if 0x5f <= o <= 0x7f:
                n = o-0x5f
                hole = self.holes.get(pc+1)
                x = int.from_bytes(code[pc+1:pc+1+n].ljust(n, b"\0"), "big")
                s.stack.insert(0, ("fixed", hole[1]) if hole and hole[0] == n else Label(x) if x in self.dests and n == (self.width or n) else x)
                b.gas += 3 if n else 2
                s.pc += 1+n
                continue
            if 0x80 <= o <= 0x9f:
                k = o & 15
                if len(s.stack) <= k + (o >= 0x90):
                    raise Lost(pc, "the stack is too short")
                if o < 0x90:
                    s.stack.insert(0, s.stack[k])
                else:
                    s.stack[0], s.stack[k+1] = s.stack[k+1], s.stack[0]
                b.gas += 3
                s.pc += 1
                continue
            if o not in CODES:
                b.end = "invalid",
                return b
            name, takes, gives, price = CODES[o]
            if len(s.stack) < takes:
                raise Lost(pc, "the stack is too short")
            a, s.stack = s.stack[:takes], s.stack[takes:]
            b.gas += price
            if name == "stop":
                b.end = "stop",
                return b
            if name in ("return", "revert"):
                try:
                    self.touch(b, a[0], a[1])
                    b.end = name, s.memory.read(*a) if a[1] != 0 else ()
                except Spent:
                    b.end = "invalid",
                return b
            if name == "selfdestruct":
                b.end = "selfdestruct", a[0]
                return b
            if name == "jump":
                s.pc = self.target(pc, a[0])
                continue
            if name == "jumpi":
                c, known = a[1], self.decide(s, a[1], b)
                if known is not None:
                    s.pc = self.target(pc, a[0]) if known else pc+1
                    continue
                to = self.target(pc, a[0])
                c, odd = positive(c)
                yes, no = (s.copy(pc+1), s.copy(to)) if odd else (s.copy(to), s.copy(pc+1))
                yes.forks = no.forks = s.forks+1
                self.learn(yes, c, True)
                self.learn(no, c, False)
                b.end = "if", c, self.follow(yes), self.follow(no), pc
                return b
            try:
                result = self.step(s, b, pc, name, a)
            except Spent:
                b.end = "invalid",
                return b
            if gives:
                result = self.settle(result)
                if isinstance(result, tuple) and result[0] == "and" and result[2] in s.narrow and (n := term.low(result[1])) and n >= s.narrow[result[2]]:
                    result = result[2]
                s.stack.insert(0, result)
            s.pc += 1

    def target(self, pc, x):
        if not isinstance(x, int):
            raise Lost(pc, f"a jump to {term.show(x)}")
        if x not in self.dests:
            raise Lost(pc, f"a jump to {x}, which is no jump target")
        return x

    @staticmethod
    def touch(b, at, n):
        if n == 0:
            return
        if isinstance(at, int) and at >> 40 or isinstance(n, int) and n >> 40:
            raise Spent
        if isinstance(at, int) and isinstance(n, int):
            b.size = max(b.size, at+n)
        elif b.size is not None:
            b.size = b.size or 0

    def step(self, s, b, pc, name, a):
        """The result of one instruction. What has an effect or an unknown result becomes a step of the block."""
        if name in PLAIN:
            if name == "iszero" and (k := self.decide(s, a[0], b)) is not None:
                return 1-k
            x = op(name, *a)
            if name == "exp" and not isinstance(a[1], int):
                b.gas += 50*32
            elif name == "exp":
                b.gas += 50*((a[1].bit_length()+7)//8)
            if isinstance(x, tuple) and x[0] in term.TRUTH and (k := self.decide(s, x, b)) is not None:
                return k
            return x
        if name in FACTS:
            return name,
        match name:
            case "calldatasize":
                return self.texts.get("size", (name,)) if self.data and not self.creation else 0
            case "calldataload":
                return self.calldata(a[0]) if not self.creation else 0
            case "codesize":
                return op("add", self.texts.get("size", ("calldatasize",)), len(self.code)-4) if self.creation else len(self.code)
            case "pc":
                return pc
            case "jumpdest" | "pop":
                return
            case "gas" | "msize":
                return self.fresh(s, b, name)
            case "mload":
                self.touch(b, a[0], 32)
                x = word(s.memory.read(a[0], 32))
                return self.calldata(x[1]) if isinstance(x, tuple) and x[0] == "calldataload" else x
            case "mstore":
                self.touch(b, a[0], 32)
                # Only a word made of several ones is taken apart, everything else stays as the code has it.
                return s.memory.write(a[0], apart(a[1]) if isinstance(a[1], tuple) and a[1][0] == "or" else [("word", a[1], 0, 32)])
            case "mstore8":
                self.touch(b, a[0], 1)
                return s.memory.write(a[0], [("word", a[1], 31, 32)])
            case "calldatacopy" | "codecopy" | "returndatacopy" | "mcopy" | "extcodecopy":
                return self.copy(s, b, pc, name, a)
            case "keccak":
                self.touch(b, *a)
                b.gas += 6*((a[1]+31)//32) if isinstance(a[1], int) else 0
                b.free |= not isinstance(a[1], int)
                x = self.hashed(s, *a)
                # The loops over a stored text compare such places, and with numbers they end. `seat` finds the hash again.
                return term.literal(x) if (self.texts or self.olds) and x[0] == "hash" and len(x) == 2 and isinstance(x[1], int) and x[1] < 256 else x
            case "sload" | "tload":
                return self.load(s, b, pc, name[0] == "t", self.seat(a[0]))
            case "sstore" | "tstore":
                t = name[0] == "t"
                a[0] = self.seat(a[0])
                if not t:
                    self.warm(s, b, ("store", a[0]), 2000)
                s.stored.insert(0, (t, a[0], a[1]))
                b.steps.append(("tstore" if t else "store", pc, a[0], a[1]))
                return
            case "balance" | "extcodesize" | "extcodehash":
                x = self.fresh(s, b, name, a[0])
                b.steps.append(("read", pc, x))
                return x
            case "selfbalance" | "blockhash" | "blobhash":
                x = self.fresh(s, b, name, *a)
                b.steps.append(("read", pc, x))
                return x
            case "returndatasize":
                return 0 if s.reply is None else s.reply[1] if s.reply[0] == "copied" else ("replysize", s.reply[1])
        if name.startswith("log"):
            self.touch(b, *a[:2])
            b.gas += 8*a[1] if isinstance(a[1], int) else 0
            b.free |= not isinstance(a[1], int)
            b.steps.append(("log", pc, tuple(a[2:]), s.memory.read(*a[:2]) if a[1] != 0 else ()))
            return
        if name in CALLS:
            value = a.pop(2) if CALLS[name] else 0
            self.touch(b, a[2], a[3])
            self.touch(b, a[4], a[5])
            if a[1] == 4 and value == 0 and name != "callcode" and a[3] == a[5]:     # account 4 gives back what it gets
                # symEcho in Exec/Step.lean keeps the full 2600 account access bound already in
                # CODES. Add the identity precompile's own charge without assuming a warm address.
                b.gas += 15 + (3*((a[3]+31)//32) if isinstance(a[3], int) else 0)
                b.free |= not isinstance(a[3], int)
                s.memory.write(a[4], s.memory.read(a[2], a[3]) if a[3] != 0 else ())
                s.reply = "copied", a[3]
                return 1
            x = self.fresh(s, b, name)
            b.gas += 34000 if value != 0 else 2600      # the account can delegate, and the price with ether has this already
            b.steps.append(("call", pc, x, a[1], value, s.memory.read(a[2], a[3]) if a[3] != 0 else (), a[0]))
            s.reply = x
            s.stored = [w for w in s.stored if name == "staticcall"]
            if a[5] != 0:
                s.memory.write(a[4], [("reply", x[1], 0, a[5])])
            return "ok", x[1]
        if name in ("create", "create2"):
            self.touch(b, a[1], a[2])
            x = self.fresh(s, b, name)
            b.steps.append(("create", pc, x, a[0], s.memory.read(a[1], a[2]), a[3] if name == "create2" else None))
            s.reply, s.stored = x, []
            return "created", x[1]
        raise Lost(pc, f"{name} is not handled")

    @staticmethod
    def warm(s, b, key, less):
        if key in s.warm:
            b.gas -= less
            b.asked.append(("warm", key, True))
        s.warm |= {key}

    def copy(self, s, b, pc, name, a):
        if name == "extcodecopy":
            raise Lost(pc, "the code of another contract is copied")
        to, at, n = a
        self.touch(b, to, n)
        b.gas += 3*((n+31)//32) if isinstance(n, int) else 0
        b.free |= not isinstance(n, int)
        if n == 0:
            return
        if name == "mcopy":
            return s.memory.write(to, s.memory.read(at, n))
        if name == "codecopy":
            if self.creation and term.linear(at)[0] >= len(self.code):      # behind the code, also if an argument says where
                return s.memory.write(to, [("calldata", term.add(at, 4-len(self.code)), n)])
            # The end of the code and what stands behind it. All of that is copied if the arguments of a creation belong to its code.
            head = self.code[at:] if self.creation and isinstance(at, int) else b""
            if head and ((rest := op("sub", n, len(head))) == op("sub", ("calldatasize",), 4) or isinstance(n, int) and n > len(head)):
                return s.memory.write(to, [head, ("calldata", 4, rest)])
            if not isinstance(at, int) or not isinstance(n, int):
                raise Lost(pc, "a part of the code is copied from a place that only the input knows")
            if self.behind and at >= len(self.code) and n % 32 == 0:
                return s.memory.write(to, [("word", ("fixed", self.behind.get(at+i-len(self.code), f"behind {at+i-len(self.code)}")), 0, 32) for i in range(0, n, 32)])
            return s.memory.write(to, [self.code[at:at+n].ljust(n, b"\0")])
        if name == "returndatacopy" and s.reply and s.reply[0] == "copied":
            raise Lost(pc, "the answer of account 4 is copied once more")
        if name == "returndatacopy":
            return s.memory.write(to, [("reply", s.reply[1], at, n)] if s.reply else [])
        if (not self.data or self.creation or at == ("calldatasize",)) and isinstance(n, int):    # behind the end there are zeros
            return s.memory.write(to, [bytes(n)])
        s.memory.write(to, [("calldata", at, n)])

    @staticmethod
    def hashed(s, at, n):
        pieces = s.memory.read(at, n) if n != 0 else ()
        if isinstance(n, int) and n % 32 == 0 and n <= 32*16:
            words, base = [], at
            for i in range(0, n, 32):
                words.append(word(s.memory.read(term.add(base, i), 32)))
            return "hash", *words
        if all(isinstance(x, bytes) for x in pieces):
            return int.from_bytes(keccak(b"".join(pieces)), "big")
        return "hashbytes", pieces

    @staticmethod
    def cached(s, transient, slot):
        """What the path knows about this slot."""
        for t, k, v in s.stored:
            if t == transient and (k == slot or k is None):     # None stands for every slot that nobody has written yet
                return v
            if t == transient and related(k, slot):
                return None

    def seat(self, slot):
        """The slot as `hash(n) + k`, if `keccak` has made a number of it."""
        if not (self.texts or self.olds) or not isinstance(slot, int) or slot < 2**64:
            return slot
        return next((term.add(("hash", n), slot-h) for h, n in SMALL.items() if 0 <= slot-h < 2**32), slot)

    def load(self, s, b, pc, transient, slot):
        if not transient:
            self.warm(s, b, ("store", slot), 2000)
            if self.still and (at := term.literal(slot)) in self.still:
                self.used = True
                return self.still[at]
        known = self.cached(s, transient, slot)
        b.asked.append(("cell", (transient, slot), known))
        if known is not None:
            return known
        if not transient and self.olds and (at := term.literal(slot)) in self.olds:
            return self.olds[at]
        x = self.fresh(s, b, "tload" if transient else "load", slot)
        b.steps.append(("read", pc, x))
        s.stored.insert(0, (transient, slot, x))
        return x


def constants(code):
    """The numbers of four bytes that the code compares something with."""
    out, pc = set(), 0
    while pc < len(code):
        n = max(0, code[pc]-0x5f) if code[pc] <= 0x7f else 0
        if 3 <= n <= 4 and 0x14 in code[pc+1+n:pc+4+n]:
            out.add(int.from_bytes(code[pc+1:pc+1+n], "big"))
        pc += 1+n
    return out


def outline(b, depth=0, most=12):
    """A tree for people."""
    pad, out = "  "*depth, []

    def data(pieces):
        return " . ".join("0x"+p.hex() if isinstance(p, bytes) else term.show(p[1]) + (f"[{p[2]}:{p[3]}]" if (p[2], p[3]) != (0, 32) else "")
                          if p[0] == "word" else str(p) for p in pieces) or "nothing"
    for x in b.steps:
        kind, pc, *rest = x
        out.append(f"{pad}{pc}: " + {"read": lambda: f"{term.show(rest[0])}", "store": lambda: f"store {term.show(rest[0])} := {term.show(rest[1])}",
                                    "tstore": lambda: f"tstore {term.show(rest[0])} := {term.show(rest[1])}",
                                    "log": lambda: f"log {[term.show(t) for t in rest[0]]} {data(rest[1])}",
                                    "call": lambda: f"{rest[0]} to {term.show(rest[1])} value {term.show(rest[2])} with {data(rest[3])}",
                                    "create": lambda: f"create {rest[0]}"}[kind]())
    e = b.end
    if e[0] == "if":
        out.append(f"{pad}if {term.show(e[1])}")
        out += [outline(e[2], depth+1), f"{pad}else", outline(e[3], depth+1)]
    elif e[0] == "loop":
        out.append(f"{pad}loop {e[1].number} at {e[1].pc} with " + ", ".join(f"{p} = {term.show(v)}" for p, v in e[1].start.items()))
        out.append(outline(e[2], depth+1))
    elif e[0] == "join":
        out.append(f"{pad}join at {e[1].pc}")
    elif e[0] == "again":
        out.append(f"{pad}again {e[1].number} with {[term.show(v) for v in e[2]]}")
    else:
        out.append(f"{pad}{e[0]} {data(e[1]) if len(e) > 1 and isinstance(e[1], tuple) and e[0] in ('return', 'revert') else ''}")
    return "\n".join(out)
