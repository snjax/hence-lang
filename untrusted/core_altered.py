"""Wrong bytecode for scripts/test_core_examples.py, whose comparison has to notice it.

`Altered` runs the example calls of a report in the interpreter of core_mutants.py. That one shares no code with the
comparison, with Anvil or with the engine. It says which changes of the code alter an example: the answer, the storage,
the events, what the other contracts get, or the code that the constructor installs. Other changes say nothing about the
comparison and are left out. A contract with an earlier version is altered in its own code, not in that of the first one.
"""
from collections import namedtuple
import random

import core_mutants
from core_mutants import CODE, ME, Play, answers, execute
from core_suite import STOP, Failure, patch, swap

# What is wrong, the new creation code and the new runtime code of the altered version, and a method whose example shows it.
Change = namedtuple("Change", "text creation runtime goal")


KINDS = "status", "answer", "calls", "events", "storage"


def outcome(result):
    """What a client can see of a transaction, in the order of KINDS: not the transient storage that it leaves, nor the gas that
    it forwards."""
    status, out, said, storage = result
    calls = [x[:2] + x[3:] if x[0] == "call" else x for x in said if x[0] in ("call", "create", "back")]
    return status, out, calls, [x for x in said if isinstance(x[0], int)], storage and {k: v for k, v in storage.items() if v}


class Altered:
    """FIRST and SECOND are the versions of the comparison, and SECOND is None if there is one version only."""
    def __init__(self, report, first, second=None):
        self.first, self.second = first, second
        self.stories = {row["signature"]: list(self.told(report, row["signature"], row["example"]))
                        for row in report["methods"] if row["example"]}
        if not report["methods"]:
            self.stories = {"constructor": list(self.told(report, "constructor", {"creation": None, "after": [], "inside": True}))}
        self.right, self.reached = {}, {}
        for goal, story in self.stories.items():
            # The places in the altered code that this example comes to. The constructor writes some fields into the code.
            (data, *call), *_ = story
            core_mutants.REACHED = second.runtime if second else execute(first.creation + data, {}, b"", *call)[1], set(), ()
            try:
                self.right[goal] = list(self.run(goal, first.creation, (second or first).runtime))
                self.reached[goal] = core_mutants.REACHED[1]
            finally:
                core_mutants.REACHED = None
            if len(self.right[goal]) != len(story) or self.right[goal][-1][0] != "returned":
                raise RuntimeError(f"the interpreter of core_mutants.py cannot run the example of {goal}: {self.right[goal][-1][:2]}")

    def told(self, report, goal, x):
        """The transactions of an example: the creation, and then the calls as far as `execute` needs them. The upgrade
        also has the address of the new code."""
        upgrade = report["upgrade"]
        made = x["creation"] or (upgrade["example"] | {"sender": upgrade["example"]["creator"]} if upgrade else report["example"])
        yield self.first.inputs(made, "constructor", ME)[0], made["sender"], made["value"], made["time"]
        version = self.first
        for name, call in [(y["method"], y) for y in x["after"]] + [(goal, x)] * (not x["inside"]):
            play = Play()
            if others := call["others"]:
                back = others["callsBack"]
                play = Play("insists" if back else "word", others["answer"],
                            *((version.inputs(back, back["method"], ME)[0], back["pays"]) if back else (b"", None)))
                play = play._replace(**answers(others))
            moves = upgrade and version is self.first and name == upgrade["method"]
            yield version.inputs(call, name, ME)[0], call["sender"], call["value"], call["time"], play, call["arguments"][0] if moves else None
            if moves:
                version = self.second

    def run(self, goal, creation, runtime):
        """What happens in this example with other code, until the first transaction that fails."""
        (data, *call), *rest = self.stories[goal]
        result = execute(creation + data, {}, b"", *call)
        yield outcome(result)
        code, later = result[1], runtime if self.second else None
        for data, sender, value, time, play, new in rest:
            if result[0] != "returned":
                return
            storage = result[3]
            if new is not None:
                storage = storage | {(new, CODE): later}
            result = execute(code, storage, data, sender, value, time, play)
            yield outcome(result)

    def alters(self, goal, creation, runtime):
        """The KINDS in which this example first differs with the altered code. The altered code itself is no difference, but a
        constructor has to install the right one. None if the interpreter does not finish: such code may be only slower."""
        right = self.right[goal]
        for i, (want, got) in enumerate(zip(right, self.run(goal, creation, runtime))):
            if i == 0 and runtime != self.first.runtime and got[0] == "returned":
                got = got[0], want[1], *got[2:]
            if got[0] == "unfinished":
                return None
            if self.second:
                got, want = [(*x[:4], x[4] and {k: v for k, v in x[4].items() if v != code}) for x, code in ((got, runtime), (want, self.second.runtime))]
            if got != want:
                return {kind for kind, a, b in zip(KINDS, got, want) if a != b}
        return set()

    def changes(self, count, seed=1):
        """Changes that alter an example, how many alter none, and of how many nobody knows it, because the interpreter does not
        finish. SSTORE becomes TSTORE, each method does nothing, one event gets another signature, a created contract gets other
        code, and COUNT random instructions that the examples come to change, half as many of them in the constructor."""
        old, creation, rng = (self.second or self.first).runtime, self.first.creation, random.Random(seed)
        found, unseen, endless = [], 0, 0

        def add(text, runtime, among, init=None, only=None):
            """Put the altered code into the creation code too, unless an upgrade brings it. With ONLY, nothing else may differ."""
            nonlocal unseen, endless
            if init is None:
                init = creation if self.second else creation.replace(old, runtime)
            goal, open_ = None, False
            for g in among:
                kinds = self.alters(g, init, runtime)
                open_ |= kinds is None
                if kinds and only in (None, kinds):
                    goal = g
                    break
            if goal is None:
                unseen, endless = unseen + (not open_), endless + open_
            else:
                found.append(Change(text, init, runtime, goal))
            return goal is not None
        if not self.second and creation.count(old) != 1:
            raise RuntimeError("the creation code does not contain the runtime code exactly once")
        for before, after in ("SSTORE", "TSTORE"), :
            if (new := swap(old, before, after)) != old:
                add(f"{before} replaced by {after}", new, self.stories)
        methods = (self.second or self.first).methods
        for goal in self.stories:
            if goal != "constructor":
                try:
                    add(f"{goal} does nothing", patch(old, methods[goal]["entry"], STOP), [goal])
                except Failure:     # a block of one instruction, with a jump into the next one
                    unseen += 1
        reached = lambda *places: [g for g, there in self.reached.items() if there.intersection(places)]
        for pc, name, word in core_mutants.disassemble(old):
            # The signature is the only constant of 32 bytes that nothing but an event uses.
            if name == "push32" and (among := reached(pc)):
                if add(f"another word at pc {pc}", old[:pc + 1] + (word ^ 1).to_bytes(32, "big") + old[pc + 33:], among, only={"events"}):
                    break
        for code in sorted({x for right in self.right.values() for *_, storage in right for x in (storage or {}).values()
                            if isinstance(x, bytes) and x != old and (old if self.second else creation).count(x) == 1}):
            other = code[:-1] + bytes([code[-1] ^ 1])
            add("the last byte of a created contract changed", old.replace(code, other), self.stories, creation.replace(code, other))
        left = count
        for pc, before, after, code in core_mutants.changes(old, set().union(*self.reached.values()), rng)[:4 * count]:
            if left and add(f"{after} instead of {before} at pc {pc}", old[:pc] + code + old[pc + len(code):],
                            reached(pc, pc - 1)):
                left -= 1
        # The constructor stands before the runtime code. An upgrade runs none.
        left, head = 0 if self.second else (count + 1) // 2, creation.find(old)
        places = {pc for pc, *_ in core_mutants.disassemble(creation[:head])}
        for pc, before, after, code in core_mutants.changes(creation[:head], places, rng)[:4 * left]:
            if left and add(f"{after} instead of {before} at pc {pc} of the constructor", old, self.stories,
                            creation[:pc] + code + creation[pc + len(code):]):
                left -= 1
        return found, unseen, endless
