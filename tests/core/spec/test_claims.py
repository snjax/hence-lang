"""Every invariant of the examples, tried as a property of the rest of its source.
Usage: python3 -B tests/core/spec/test_claims.py [--part K/N] [--jobs J] [--keep DIR | --read DIR] [--write] [SOURCE ...]

The property engine should prove a rule that follows from the others and refute
one that does not. `claims.json` has the expected result of each rule: `proved`,
`refuted` or `open`. A worse result fails, a better one is only printed.
--write stores the results. Parts can run on different machines: give each of them
--keep, collect the directories, and compare or store everything with --read.

A rule is refuted by numbers: a call and the state before and after it. They are
evaluated here with the interpreter in simulate.py, which knows nothing about the
prover. The rule holds before. The method and all other rules allow the state
after, and there the rule is false. `field = ?` takes the value of the example,
because without the rule there may be several.
Some examples cannot be evaluated, for example if a key is not a plain name.
Then the result is `refuted unchecked`, and it counts as worse than `refuted`.

This takes long, so it is no part of the tests for each commit. Run it before a release."""
import argparse, json, re, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from simulate import ROOT, Contract, Revert, Run, Stuck, World

HERE = Path(__file__).parent
STORE = HERE / "claims.json"
ORDER = ["wrong", "fault", "open", "refuted unchecked"]  # Then proved or refuted, between which no change is fine.
AMBIENT = {"caller": 0, "self": 1, "paid": 0, "balance": 0, "now": 0}


class Unclear(Exception):
    """The example cannot be evaluated. This says nothing about the rule."""


def holds(run, state, rule, first=False):
    try:
        run.check(state, first, [rule])
    except Stuck:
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


def evaluate(spec, index, entry, example):
    """Confirms that the example breaks the rule and nothing else. Raises Unclear or AssertionError."""
    if example is None:
        raise Unclear("there are no numbers")
    rest = {**spec, "invariants": [r for i, r in enumerate(spec["invariants"]) if i != index]}
    rule = spec["invariants"][index]["rule"]
    first = entry == "constructor"
    method = spec["constructor"] if first else spec["receive"] if entry == "receive()" else \
        next(m for m in spec["methods"] if m["signature"] == entry)
    given = [(name, int(n)) for name, n in example["call"]]
    names = AMBIENT | dict(given)
    args = []
    for s in method["inputs"]:
        if s.get("count"):
            raise Unclear("an argument is a list")
        args.append(names.get(s["name"], 0))
    # Answers without a name, in their order.
    loose = [n for name, n in given if re.fullmatch(r"x[✝¹²³⁴⁵⁶⁷⁸⁹⁰]*", name) and all(s["name"] != name for s in method["inputs"])]

    def place(text):
        table, keys = re.fullmatch(r"([^\[]+)(?:\[(.*)\])?", text).groups()
        found = []
        for key in keys.split(", ") if keys else []:
            if not key.isdigit() and key not in names and key not in {s["name"] for s in method["inputs"]}:
                raise Unclear(f"the key {key} is not a name")
            found.append(int(key) if key.isdigit() else names.get(key, 0))
        return table, tuple(found)

    before, after = {}, {}
    for name, old, new in example["state"]:
        at = place(name)
        if old is not None and before.setdefault(at, int(old)) != int(old):
            raise Unclear(f"two values for {at}")
        if new is not None:
            after[at] = int(new)
    world = Answering(names, loose)
    world.solution = Solution(after)
    contract = Contract(rest)
    world.at[names["self"]] = contract
    # Otherwise `paid` is a variable of the method.
    run = Calling(world, contract, names["caller"], names["self"], names["paid"] if method["payable"] else 0)
    run.ctx["balance"] = names["balance"]
    if not first:
        # Other members of a table have what is missing in its sum.
        for r in [r["rule"] for r in spec["invariants"] if r["rule"][0] == "sum"]:
            gap = run.eval(r[2], [], before) - sum(v for (t, _), v in before.items() if t == r[1])
            if gap > 0:
                types = next(t["keys"] for t in spec["tables"] if t["name"] == r[1])
                before[r[1], tuple(987654321 for _ in types)] = gap
        contract.state.update(before)
        run.state = dict(before)
        for r in spec["invariants"]:
            assert holds(run, before, r["rule"]), f"line {r['line']} is false before the call"
    try:
        run.method(method, args, first)
    except Revert as e:
        raise AssertionError(f"the call fails: {e}") from e
    except Stuck as e:
        raise AssertionError(str(e)) from e
    assert not holds(run, contract.state, rule, first), "the rule still holds after the call"


class Solution(dict):
    def __missing__(self, at):
        raise Unclear(f"no value for {at}")


def attempt(source, folder, seconds):
    """The results of one source, as `LINE RESULT` in the order of its rules, and what to print.
    Without a time limit it reads an earlier output."""
    file = Path(folder) / (re.sub(r"\W", "_", source) + ".lean")
    if seconds:
        file.write_text((HERE / "claims.lean").read_text() + f'claims "{source}"\n')
    out = file.with_suffix(".out")
    if seconds:
        run = subprocess.run(["timeout", "-k", "5", str(seconds), "lake", "env", "lean", "--json", file], cwd=ROOT, capture_output=True, text=True)
        out.write_text(f"{run.stdout}{run.stderr}\nexit {run.returncode}\n")
    text = out.read_text() if out.exists() else "it did not run"
    spec, results, notes, spent = None, [], [], 0
    for line in text.splitlines():
        said = json.loads(line)["data"] if line.startswith("{") else line
        if said.startswith("spec {"):
            spec = json.loads(said[5:])
        elif said.startswith("refused "):
            return None, [said], 0
        elif said.startswith("claim "):
            c = json.loads(said[6:])
            result, spent = c["status"], spent + c["ms"]
            if result == "open" and all(o["example"] for o in c["open"]):
                result = "refuted"
                for o in c["open"]:
                    try:
                        evaluate(spec, c["index"], o["entry"], o["example"])
                    except Unclear as e:
                        result = "refuted unchecked"
                        notes.append(f"line {c['line']}, {o['entry']}: not evaluated, {e}")
                    except AssertionError as e:
                        # The prover gave numbers that are no counterexample.
                        result = "wrong"
                        notes.append(f"line {c['line']}, {o['entry']}: WRONG EXAMPLE, {e}: {json.dumps(o['example'])}")
                        break
            elif result == "fault":
                notes.append(f"line {c['line']}: {c['why'][:300]}")
            results.append(f"{c['line']} {result}")
    if not text.endswith("\nexit 0\n") or spec is None or len(results) != len(spec["invariants"]):
        notes.append(f"Lean stopped after {len(results)} rules: {text[-300:]}")
        results.append("0 fault")
    return results, notes, spent / 1000


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sources", nargs="*")
    ap.add_argument("--part", default="1/1", help="K/N runs only the K-th of N parts")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--seconds", type=int, default=1200, help="limit for one source")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--keep", help="keep the Lean files and their output here")
    ap.add_argument("--read", help="use the output that --keep has left here")
    args = ap.parse_args()
    stored = json.loads(STORE.read_text()) if STORE.exists() else {}
    k, n = map(int, args.part.split("/"))
    files = sorted(str(f.relative_to(ROOT)) for d in ("examples", "tests") for f in (ROOT / d).rglob("*.hence"))
    sources = (args.sources or (files if args.write else list(stored)))[k-1::n]
    worse, better, counts = [], [], Counter()
    with tempfile.TemporaryDirectory(prefix="hence-claims-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        folder = args.read or args.keep or tmp
        Path(folder).mkdir(parents=True, exist_ok=True)
        for source, (results, notes, spent) in zip(sources, pool.map(lambda s: attempt(s, folder, 0 if args.read else args.seconds), sources)):
            if not results and source not in stored:
                continue
            results = results or []
            counts.update(r.split(" ", 1)[1] for r in results)
            print(f"{source}: {', '.join(results) or 'no rules'} ({spent:.0f} s)", *notes, sep="\n  ", flush=True)
            expected = stored.get(source, [])
            if args.write:
                stored[source] = results
            elif results != expected:
                fine = len(results) == len(expected) and all(x == y or rank(y) > rank(x) for x, y in zip(expected, results))
                (better if fine else worse).append(f"{source}: {expected} became {results}")
            if any(r.endswith("wrong") for r in results):
                worse.append(f"{source}: the prover gave a wrong example")
    if args.write:
        STORE.write_text(json.dumps(dict(sorted(stored.items())), indent=1) + "\n")
    for title, rows in ("better, please store it with --write", better), ("WORSE", worse):
        for row in rows:
            print(f"{title}: {row}")
    print(f"{len(sources)} sources, {sum(counts.values())} rules: {dict(counts)}, {len(worse)} worse, {len(better)} better")
    return bool(worse)


def rank(row):
    result = row.split(" ", 1)[1]
    return ORDER.index(result) if result in ORDER else len(ORDER)


if __name__ == "__main__":
    raise SystemExit(main())
