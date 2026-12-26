"""Calls from the constructor on that end with a claim that is false.

The property prover looks at one call at a time, from any state that the rules allow. Its numbers can start from a state that no
calls lead to, and then the claim can be true. So `hence prove` says that a claim fails only if calls are found here that break it.
They are tried at random on core_simulate.py, which knows nothing about the prover. Finding none shows nothing.

As a program it reads a list of cases as JSON from its input and prints one line for each: a list of [line of the claim, method, calls]."""
import json, random, resource, subprocess, sys, time
from pathlib import Path

from core_example import MEMORY, Unclear, holds
from core_simulate import Contract, Revert, Run, Stuck, Undetermined, World, bound, wire

ME, PEOPLE = 1, (2, 3, 4)
LONGEST = 12
SECONDS = 4


class Playing(World):
    """Everybody has the ether that they send. Other contracts answer with any numbers of the right types."""

    def __init__(self, number):
        super().__init__(0)
        self.number, self.answers = number, []

    def message(self, sender, address, name, args, value):
        if address in self.at:
            return super().message(sender, address, name, args, value)
        self.pay(sender, address, value)
        out = [self.number(s) for s in flat(self.step["method"]["outputs"])] if self.step["op"] == "call" else []
        self.answers += out
        return tuple(out)


class Calling(Run):
    def outside(self, s, ev):
        # A certified contract cannot answer everything, nor can one with assumptions.
        if s["op"] == "create" or s.get("trust", ["abi"])[0] != "abi":
            raise Unclear("it depends on another contract")
        self.w.step = s
        return super().outside(s, ev)

    def unknown(self, state, place, least, choice):
        try:
            return super().unknown(state, place, least, choice)
        except Undetermined:
            pass
        rules = [i["rule"] for i in self.c.spec["invariants"] if place[0] in names(i["rule"])]
        top = bound(self.c.types[place[0]]) or self.largest

        def true(e, n):
            try:
                return self.eval(e, [], {**state, place: n})
            except Revert:
                return 0

        def turn(sign):
            """The last number before `sign` changes, if it does so once."""
            lo, hi = 0, top - 1
            if sign(lo) == sign(hi):
                return 0
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (mid, hi) if sign(mid) == sign(0) else (lo, mid)
            return lo
        near = {least}
        for e in (p for r in rules if r[0] == "holds" for p in parts(r[1])):
            if e[0] == "eq":
                near.add(turn(lambda n: true(e[1], n) < true(e[2], n)))
                near.add(turn(lambda n: true(e[1], n) <= true(e[2], n)))
            else:
                near.add(turn(lambda n: true(e, n) == 1))

        def fits(n):
            try:
                self.check({**state, place: n}, False, [r for r in rules if r[0] != "grows"])
            except (Revert, Stuck):
                return False
            return n >= least
        right = [n for n in sorted({n + d for n in near for d in (-1, 0, 1) if 0 <= n + d < top}) if fits(n)]
        if not right:
            raise Revert("no value satisfies the invariants")
        n = right[-1] if choice == "greatest" else right[0]
        if {"greatest": n + 1 < top and fits(n + 1), "least": n > least and fits(n - 1), "only": len(right) > 1}[choice]:
            raise Unclear(f"{place[0]} has several values")
        return n


def flat(slots):
    return [s for s in slots for _ in range(s.get("count", 1))]


def names(e):
    return {x for y in e for x in names(y)} if isinstance(e, list) else {e} if isinstance(e, str) else set()


def parts(e):
    """The conditions that `&&` joins."""
    return [*parts(e[1]), *parts(e[2])] if e[0] == "ite" and e[3] == 0 else [e]


def literals(e):
    if isinstance(e, dict):
        e = [v for k, v in e.items() if k != "line"]
    return {n for x in e for n in literals(x)} if isinstance(e, list) else {e} if type(e) is int else set()


def transact(world, contract, method, call):
    """One transaction. If the specification gives it no result, it changes nothing."""
    old = dict(contract.state), dict(world.ether)
    world.time, world.answers = call.get("now", 0), []
    world.ether[call["caller"]] = world.ether.get(call["caller"], 0) + call["paid"]
    try:
        world.pay(call["caller"], ME, call["paid"])
        run = Calling(world, contract, call["caller"], ME, call["paid"])
        run.name = call["entry"]
        run.method(method, call["args"], call["entry"] == "constructor")
        return True
    except (Revert, Stuck, Unclear, ArithmeticError, RecursionError, StopIteration, ValueError):
        (contract.state, world.ether), contract.running = old, False
        return False


def broken(claims, contract, before, entry):
    """The claims that are false after a call, though all were true before it."""
    run = Run(World(), contract, 0, ME, 0)
    run.state, run.name = before, entry
    return [c for c in claims if entry not in c.get("except", ()) and not holds(run, contract.state, c["rule"], entry == "constructor")]


def breaks(spec, claim, calls):
    """Whether all these calls succeed and the last one breaks the claim."""
    left = []
    world, contract = Playing(lambda slot: left.pop(0) if left else 0), Contract(spec)
    world.at[ME] = contract
    methods = {m["signature"]: m for m in spec["methods"]} | {"receive()": spec["receive"], "constructor": spec["constructor"]}
    for call in calls:
        before, left[:] = dict(contract.state), call["answers"]
        method = methods[call["entry"]]
        if method and not transact(world, contract, method, call):
            return False
    return bool(broken([claim], contract, before, calls[-1]["entry"]))


def shorter(spec, claim, calls):
    """Without the calls between the first and the last one that are not needed."""
    for i in range(len(calls) - 2, 0, -1):
        if breaks(spec, claim, fewer := calls[:i] + calls[i + 1:]):
            calls = fewer
    return calls


def histories(spec, claims, wanted, given, starts=(), seconds=SECONDS, seed=0):
    """Calls that break a claim, by the line of the claim and the method that breaks it. `wanted` has the places that
    matter, and `given` the numbers of the examples. Nothing comes before a constructor, so its examples, as values by their
    names, are tried first. After `seconds` or with all that is wanted the search is over."""
    rand, end, found = random.Random(seed), time.monotonic() + seconds, {}
    known = literals([spec["constructor"], spec["methods"], spec["receive"], spec["invariants"], claims]) | set(given)
    pool = sorted({0, 1, 2, 3} | {n + d for n in known for d in (-1, 0, 1) if 0 <= n + d < 2**256})
    methods = {m["signature"]: m for m in spec["methods"] if not m["view"]} | ({"receive()": spec["receive"]} if spec["receive"] else {})
    first, entries, starts = spec["constructor"], list(methods), list(starts)

    def number(slot):
        if slot["type"] == "address":
            return rand.choice(PEOPLE)
        way = rand.random()
        n = rand.choice(pool) if way < 0.6 else rand.randrange(12) if way < 0.85 else rand.randrange(1 << rand.choice((8, 32, 64, 128)))
        tops = [b for b in (wire(slot), bound(slot["type"])) if b is not None]
        return n % min(tops) if tops else n

    while time.monotonic() < end and not wanted <= found.keys():
        world, contract, now, done = Playing(number), Contract(spec), 10**9, []
        world.at[ME] = contract
        for i in range(LONGEST):
            entry = "constructor" if i == 0 else rand.choice(entries) if entries else None
            if entry is None:
                break
            method = methods[entry] if i else first
            for _ in range(4 if i else 20):
                now += rand.choice((0, 1, 100, 10**6))
                call = {"entry": entry, "caller": rand.choice(PEOPLE), "now": now, "args": [number(s) for s in flat(method["inputs"])] if method else [],
                        "paid": number({"abi": "uint96", "type": "uint"}) if method and method["payable"] else 0}
                if i == 0 and starts:
                    named = starts.pop()
                    call |= {"caller": named.get("caller", 0), "args": [named.get(s["name"], 0) for s in flat(method["inputs"])] if method else [],
                             "paid": named.get("paid", 0) if method and method["payable"] else 0, "now": named.get("now", now)}
                before = dict(contract.state)
                if method is None or transact(world, contract, method, call):
                    done.append({**call, "answers": world.answers})
                    break
            else:
                if i == 0:
                    break
                continue
            if bad := broken(claims, contract, before, entry):
                for c in bad:
                    if (c["line"], entry) not in found:
                        found[c["line"], entry] = shorter(spec, c, done)
                break
            if time.monotonic() > end:
                break
    return found


def search(cases):
    """For each case, a list of the arguments of `histories`: what it finds. Any trouble here means nothing."""
    try:
        run = subprocess.run([sys.executable, "-B", __file__], input=json.dumps(cases), capture_output=True, text=True, timeout=(SECONDS + 5) * len(cases))
        rows = [json.loads(x) for x in run.stdout.splitlines()]
    except (OSError, ValueError, subprocess.TimeoutExpired):
        rows = []
    return [{(line, entry): calls for line, entry, calls in row} for row in rows + [[]] * (len(cases) - len(rows))]


def main():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    for spec, claims, wanted, given, starts in json.load(sys.stdin):
        try:
            found = histories(spec, claims, {tuple(x) for x in wanted}, given, starts)
        except Exception as exc:
            print(f"{type(exc).__name__}: {exc}", file=sys.stderr)
            found = {}
        # The time says something only where the contract reads it.
        if '["ctx", "time"]' not in json.dumps([spec, claims]):
            found = {at: [{k: v for k, v in call.items() if k != "now"} for call in calls] for at, calls in found.items()}
        print(json.dumps([[*at, calls] for at, calls in found.items()]), flush=True)


if __name__ == "__main__":
    main()
