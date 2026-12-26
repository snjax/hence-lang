"""Does the example of a claim that is not proved break this claim and nothing else?

The property prover finds examples as numbers for a condition of its proof. A state with these numbers can break another
rule, and then the example says nothing about the protocol. So each one is played with core_simulate.py, which knows
nothing about the prover: all rules hold before the call, the call succeeds, and afterwards the claim is false.

As a program it reads a list of cases as JSON from its input and prints one line for each: null, or why the example is none."""
import json, re, resource, subprocess, sys
from pathlib import Path

from core_simulate import Contract, Revert, Run, Stuck, World, bound

AMBIENT = {"caller": 0, "self": 1, "paid": 0, "balance": 0, "now": 0}
# Accounts that the example does not name, for the rest of a sum.
OTHERS = 987654321
SECONDS, MEMORY = 30, 4 << 30


class Unclear(Exception):
    """The example cannot be evaluated. This says nothing about the claim."""


def holds(run, state, rule, first=False):
    try:
        run.check(state, first, [rule])
    except (Stuck, Revert):
        return False
    return True


class Answering(World):
    """Foreign contracts give the answers of the example."""

    def __init__(self, names, loose):
        super().__init__(names["now"])
        self.names, self.loose = names, list(loose)

    def message(self, sender, address, name, args, value):
        step = self.step
        out = []
        for i in range(sum(s.get("count", 1) for s in step["method"]["outputs"])):
            name = (step.get("names") or [None] * 9)[i] if i < len(step.get("names") or []) else None
            out.append(self.names[name] if name in self.names else self.loose.pop(0) if self.loose else 1)
        return tuple(out)

    def pay(self, sender, to, value):
        pass


class Calling(Run):
    def outside(self, s, ev):
        if s["op"] == "create":
            raise Unclear("it creates a contract")
        self.w.step = s
        return super().outside(s, ev)


class Solution(dict):
    def __missing__(self, at):
        raise Unclear(f"no value for {at}")


def completed(run, rules, before):
    """The state of the example with a rest for every sum, at accounts that the example does not name. All sums share these
    accounts, and one may not be allowed to have the whole rest, so it is divided among more and more of them."""
    gaps = {}
    if any(r["rule"][0] == "adds" for r in rules):
        raise Unclear("a sum over a part of the records")
    for r in rules:
        if r["rule"][0] == "sum":
            _, table, total = r["rule"]
            gaps[table] = run.eval(total, [], before) - sum(v for (t, _), v in before.items() if t == table)
    wrong = None
    for n in (1, 2, 3, 4, 8, 16, 64):
        state = dict(before)
        for table, gap in gaps.items():
            tops = [bound(ty) for ty in next(t["keys"] for t in run.c.spec["tables"] if t["name"] == table)]
            # A type with few values has no such accounts, so there it is the first keys that the example leaves out.
            keys = dict.fromkeys((table, tuple(OTHERS + i if b is None or b > OTHERS + 64 else i % b for b in tops)) for i in range(64))
            keys = [k for k in keys if k not in before][:n if gap > 0 else 0]
            for i, k in enumerate(keys):
                state[k] = gap // len(keys) + (i < gap % len(keys))
        # A rule about the change says nothing about one state.
        run.state = dict(state)
        wrong = next((r for r in rules if not holds(run, state, r["rule"])), None)
        if wrong is None:
            return state
        if all(gap <= 0 for gap in gaps.values()):
            break
    raise AssertionError(f"line {wrong['line']} is false before the call")


def evaluate(spec, claims, claim, entry, example):
    """Confirms that the example breaks the claim and nothing else. Raises Unclear or AssertionError.
    `claims` hold before the call like the invariants of `spec`, and `claim` is one of them.
    An argument that the example leaves out is 0. So a call that needs it fails, and the lost name is noticed."""
    if example is None:
        raise Unclear("there are no numbers")
    first = entry == "constructor"
    method = spec["constructor"] if first else spec["receive"] if entry == "receive()" else \
        next(m for m in spec["methods"] if m["signature"] == entry)
    given = [(name, int(n)) for name, n in example["call"]]
    names = AMBIENT | dict(given)
    args = []
    for s in method["inputs"] if method else []:
        if s.get("count"):
            raise Unclear("an argument is a list")
        args.append(names.get(s["name"], 0))
    # Answers without a name, in their order.
    loose = [n for name, n in given if re.fullmatch(r"x[✝¹²³⁴⁵⁶⁷⁸⁹⁰]*", name) and all(s["name"] != name for s in method["inputs"])]
    fields = {name: (old, new) for name, old, new in example["state"] if "[" not in name}

    def key(text):
        """A number, a name of the call, or a field before or after it."""
        if text.isdigit():
            return int(text)
        if field := re.fullmatch(r'(s|after) "([^"]+)" \[\]', text):
            old, new = fields.get(field[2], (None, None))
            value = new if field[1] == "after" and new is not None else old
            if value is None:
                raise Unclear(f"the key {text} has no value")
            return int(value)
        if text not in names and text not in {s["name"] for s in method["inputs"]}:
            raise Unclear(f"the key {text} is not a name")
        return names.get(text, 0)

    def place(text):
        table, keys = re.fullmatch(r"([^\[]+)(?:\[(.*)\])?", text).groups()
        return table, tuple(key(k) for k in keys.split(", ")) if keys else ()

    before, after = {}, {}
    for name, old, new in example["state"]:
        at = place(name)
        if old is not None and before.setdefault(at, int(old)) != int(old):
            raise Unclear(f"two values for {at}")
        if new is not None:
            after[at] = int(new)
    world = Answering(names, loose)
    world.solution = Solution(after)
    contract = Contract(spec)
    world.at[names["self"]] = contract
    # Otherwise `paid` is a variable of the method.
    paid = names["paid"] if method["payable"] else 0
    run = Calling(world, contract, names["caller"], names["self"], paid)
    # The contract already has what the call paid, and the prover knows it. An example that says nothing about the balance fits any.
    run.ctx["balance"] = dict(given).get("balance", paid)
    assert paid <= run.ctx["balance"], "the call pays more than the contract has then"
    run.name = entry
    if not first:
        before = completed(run, [*spec["invariants"], *claims], before)
        contract.state.update(before)
        run.state = dict(before)
    try:
        run.method(method, args, first)
    except Revert as e:
        raise AssertionError(f"the call fails: {e}") from e
    except Stuck as e:
        raise AssertionError(str(e)) from e
    assert not holds(run, contract.state, claim["rule"], first), "the claim still holds after the call"


def confirmed(cases):
    """For each case, a list of the arguments of `evaluate`: does the example break the claim? Any trouble here means no.
    The evaluation has a process of its own, because numbers can make it arbitrarily long."""
    try:
        run = subprocess.run([sys.executable, "-B", __file__], input=json.dumps(cases), capture_output=True, text=True, timeout=SECONDS)
        out = run.stdout
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout or ""
        out = out.decode() if isinstance(out, bytes) else out
    except Exception:
        out = ""
    said = [x == "null" for x in out.splitlines()][:len(cases)]
    return said + [False] * (len(cases) - len(said))


def main():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
    for case in json.load(sys.stdin):
        try:
            evaluate(*case)
            why = None
        except Exception as exc:
            why = f"{type(exc).__name__}: {exc}"
        print(json.dumps(why), flush=True)


if __name__ == "__main__":
    main()
