"""Histories in which a number of the state outgrows its word.

A state number has one word. Where the lowering cannot tell that a new value
fits, the certificate has to prove it, and the bytecode does not check it. Some
sources promise nothing of the kind. This search looks for a proof of that: calls
after a deployment, all of them successful, that end in a larger number.

It runs a variant of the program that logs such values. A failed call leaves no
log, so a history that is found is a real one. Nothing follows if none is found.
"""
from random import Random

from . import texts
from .evm import MAX, selector
from .interp import Broken, World, encode

EVENT = "$excess"
PEOPLE = [0xa11ce000+i for i in range(3)]
ETHER = 10**27          # what each of them owns, more than there is
HISTORIES, CALLS = 24, 10


def constants(x):
    if isinstance(x, dict):
        return set().union(*(constants(v) for k, v in x.items() if k not in ("line", "length", "count")))
    if isinstance(x, list):
        return set().union(*map(constants, x))
    return {x} if isinstance(x, int) and not isinstance(x, bool) else set()


def creates(steps):
    return any(s["op"] == "create" or creates([*s.get("yes", []), *s.get("no", []), *s.get("body", [])]) for s in steps)


def show(n):
    for k in range(64, 513):
        if abs(n-(1 << k)) < 100:
            return f"2^{k}"+(f"{n-(1 << k):+}" if n != 1 << k else "")
    return str(n) if n < 10**24 else f"{n:#x}"


class Search:
    """With `broken`, a function of the storage, calls count that end in a state for which it returns something."""
    def __init__(self, spec, program, broken=None, seed=0):
        self.broken = broken
        self.spec, self.program, self.rng = spec, program, Random(seed)
        self.topic = program.events[EVENT].topic if EVENT in program.events else None
        fixed = {n for n in constants(spec) if n <= MAX}
        self.numbers = sorted({0, 1, 2, 10**9, 10**18, 1 << 128, 1 << 255, MAX, *fixed, *(n+1 for n in fixed if n < MAX)})

    def number(self, state):
        rng = self.rng
        x = rng.choice(self.numbers if not state or rng.random() < .7 else state)
        return rng.choice([x, x, x, max(x-1, 0), min(x+1, MAX), x//2, min(2*x, MAX), MAX-x, rng.randrange(1 << rng.randrange(1, 257))])

    def arguments(self, slots, state, places):
        """Values and their words. Strings are empty and share one length word."""
        rng, out, words = self.rng, [], []
        flat = [s for s in slots for _ in range(s.get("count", 1))]
        heads = sum(2 if s["abi"].startswith("(") else 1 for s in flat)
        for s in flat:
            t = s["type"]
            if texts.is_text(t):
                out.append('""')
                words.append(32*heads)
            elif s["abi"].startswith("("):
                x = self.number(state)*rng.choice([1, 1, MAX+1])+rng.choice([0, self.number(state)])
                out.append(show(x))
                words += divmod(x, MAX+1)
            else:
                top = 160 if t == "address" else None
                x = rng.choice(places) if top else rng.randrange(2) if t == "bool" else rng.randrange(t[1]) if (
                    isinstance(t, list) and t[0] in ("index", "below")) else self.number(state)
                out.append(f"{x:#x}" if top else show(x))
                words.append(x)
        return out, words+[0]

    def run(self, history):
        """The names of the fields that outgrow their word in the last call, or None if a call fails."""
        w = World()
        for p in PEOPLE:
            w.at(p).balance = ETHER
        a, found = 0, []
        for sender, m, words, value, _ in history:
            w.logs.clear()
            try:
                if a:
                    ok, _ = w.transact(sender, a, selector(m["signature"]).to_bytes(4, "big")+encode(*words) if m["name"] else b"", value)
                else:
                    a, _ = w.deploy(sender, self.program, words, value)
                    ok = a
            except Broken:
                if any(t[0] == self.topic for _, t, _ in w.logs):
                    return None, w, a       # the value was cut before
                raise
            if not ok:
                return None, w, a
            found = [int.from_bytes(d, "big") for _, t, d in w.logs if t and t[0] == self.topic]
            if self.broken:
                found = [x] if (x := self.broken(w.at(a).storage)) else []
        return found, w, a

    def step(self, m, state, places):
        shown, words = self.arguments(m["inputs"], state, places)
        value = self.rng.choice([0, 1, self.number(state) % ETHER]) if m["payable"] else 0
        text = f"{m['name'] or ('constructor' if m is self.spec['constructor'] else 'receive')}({', '.join(shown)})"
        return self.rng.choice(PEOPLE), m, words, value, text+(f" with {show(value)} wei" if value else "")

    def find(self):
        """The field and the calls of the shortest example, or None."""
        hits = []
        methods = [m for m in [*self.spec["methods"], self.spec["receive"]] if m and not m["view"]]
        for _ in range(HISTORIES*(8 if self.broken else 1)):     # one call is often enough, and small numbers say more
            history = [self.step(self.spec["constructor"], [], PEOPLE)]
            found, w, a = self.run(history)
            for _ in range(CALLS):
                if found is None or found or not methods:
                    break
                state = [v for v in w.at(a).storage.values() if v]
                longer = history+[self.step(self.rng.choice(methods), state, PEOPLE+[a])]
                after, x, _ = self.run(longer)
                if after is not None:
                    history, found, w = longer, after, x
            if found:
                k = 1
                while k < len(history)-1:       # leave out the calls that are not needed
                    shorter = history[:k]+history[k+1:]
                    if (less := self.run(shorter)[0]):
                        history, found = shorter, less
                    else:
                        k += 1
                hits.append((found[0], [text for _, _, _, _, text in history if text != "constructor()"], history))
        return min(hits, key=lambda x: (len(x[1]), sum(map(len, x[1]))), default=None)
