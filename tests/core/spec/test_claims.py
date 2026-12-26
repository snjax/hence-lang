"""Every invariant of the examples, tried as a property of the rest of its source.
Usage: python3 -B tests/core/spec/test_claims.py [--part K/N] [--jobs J] [--keep DIR | --read DIR] [--write | --stored] [SOURCE ...]

The property engine should prove a rule that follows from the others and refute
one that does not. `claims.json` has the expected result of each rule: `proved`,
`refuted` or `open`, also if there is no answer in time. A worse result fails, a better one is only printed. The same
result on another line is printed too.
--write stores the results. Parts can run on different machines: give each of them
--keep, collect the files in one directory, and compare or store everything with --read.

Before any proof the list is compared with the sources: it must not be missing or
empty, and every source with rules needs an entry. With --stored nothing else
happens. That takes seconds and needs no prover.

A rule is refuted by numbers: a call and the state before and after it. They are
evaluated with scripts/core_example.py, as in `hence prove`. It knows nothing about the
prover. The rule holds before. The method and all other rules allow the state
after, and there the rule is false. `field = ?` takes the value of the example,
because without the rule there may be several.
Some examples cannot be evaluated, for example if a key is not a plain name.
Then the result is `refuted unchecked`, and it counts as worse than `refuted`.
If the numbers break another rule or not the claim, they are no example, and the rule is `open`.

With --jobs 12 on 20 threads this takes about seven minutes. It is no part of the tests
for each commit. Run it before a release."""
import argparse, json, re, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path[:0] = str(Path(__file__).parent), str(Path(__file__).resolve().parents[3] / "scripts")
import core
import core_solvers
from core_example import Unclear, evaluate
from simulate import ROOT

HERE = Path(__file__).parent
STORE = HERE / "claims.json"
# With the compiled tactics of scripts/core_native.py, if they fit this engine.
core.tactics("compiled")
LIBRARY = [f"--load-dynlib={core.compiled}"] if core.compiled else []
ORDER = ["fault", "open", "refuted unchecked"]  # Then proved or refuted, between which no change is fine.


# Their rules have no answer in 400 seconds, so a run would cost much time and notice nothing. They are tried if somebody names them.
ON_REQUEST = {"tests/core/refute/QuayMarket.hence"}


def lean(folder, name, head, text, seconds):
    """The messages of a Lean file. Without a time limit it reads those of an earlier run."""
    file = Path(folder) / f"{name}.lean"
    out = file.with_suffix(".out")
    if seconds:
        file.write_text((HERE / head).read_text() + text)
        run = subprocess.run(["timeout", "-k", "5", str(seconds), "lake", "env", "lean", *LIBRARY, "--json", file], cwd=ROOT, capture_output=True, text=True)
        out.write_text(f"{run.stdout}{run.stderr}\nexit {run.returncode}\n")
    text = out.read_text() if out.exists() else "it did not run"
    return [json.loads(line)["data"] for line in text.splitlines() if line.startswith("{")], text


def attempt(source, spec, index, folder, seconds):
    """The result of one rule, what to print, and the seconds it took."""
    said, text = lean(folder, re.sub(r"\W", "_", f"{source} {index}"), "claims.lean", f'claim "{source}" {index}\n', seconds)
    said = [json.loads(x[6:]) for x in said if x.startswith("claim ")]
    if text.endswith("\nexit 124\n"):
        return "open", ["no answer in time"], seconds or 0
    if len(said) != 1 or not text.endswith("\nexit 0\n"):
        return "fault", [f"Lean stopped: {text[-300:].strip()}"], 0
    c, notes = said[0], []
    result = c["status"]
    if result == "open" and all(o["example"] for o in c["open"]):
        result = "refuted"
        rule = spec["invariants"][index]
        rest = [r for r in spec["invariants"] if r is not rule]
        for o in c["open"]:
            try:
                evaluate({**spec, "invariants": rest}, [rule], rule, o["entry"], o["example"])
            except Unclear as e:
                result = "refuted unchecked"
                notes.append(f"{o['entry']}: not evaluated, {e}")
            except AssertionError as e:
                # These numbers break no claim, so `hence prove` does not show them either.
                result = "open"
                notes.append(f"{o['entry']}: no example, {e}: {json.dumps(o['example'])}")
                break
    elif result == "fault":
        notes.append(c["why"][:300])
    return result, notes, c["ms"] / 1000


def read(sources, folder, seconds):
    """The specifications of the sources that parse. Other tests need sources that do not."""
    said, text = lean(folder, "sources", "sources.lean", "".join(f'read "{s}"\n' for s in sources), seconds)
    said = [x for x in said if x.startswith(("spec ", "refused "))]
    # --read can take a part of the sources from an earlier run over more of them.
    asked = sources if seconds else re.findall(r'^read "(.+)"$', (Path(folder) / "sources.lean").read_text(), re.M)
    if len(said) != len(asked) or not {*sources} <= {*asked}:
        sys.exit(f"the sources were not read: {text[-500:]}")
    found = dict(zip(asked, said))
    return {s: json.loads(found[s][5:]) for s in sources if found[s].startswith("spec ")}


def gaps(stored, specs):
    """Rules that no stored result would ever be compared with, and results without a rule."""
    ruled = {s for s, p in specs.items() if p["invariants"]}
    yield from (f"{s}: has rules and no stored results" for s in sorted(ruled - stored.keys()))
    yield from (f"{s}: has stored results and no rules" for s in sorted(stored.keys() - ruled))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sources", nargs="*")
    ap.add_argument("--part", default="1/1", help="K/N tries only the rules of the K-th of N parts")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--seconds", type=int, default=1200, help="limit for one rule")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--stored", action="store_true", help="only compare the list with the sources")
    ap.add_argument("--store", type=Path, default=STORE, help="another list of results")
    ap.add_argument("--keep", help="keep the Lean files and their output here")
    ap.add_argument("--read", help="use the output that --keep has left here")
    args = ap.parse_args()
    k, n = map(int, args.part.split("/"))
    if not 1 <= k <= n:
        ap.error("--part needs 1 <= K <= N")
    if args.write and (n > 1 or args.stored):
        ap.error("one part cannot store the results, see --read" if n > 1 else "--write and --stored exclude each other")
    if not (args.stored or args.read):
        core_solvers.find()
    stored = json.loads(args.store.read_text()) if args.store.exists() else {}
    if not stored and not args.write:
        sys.exit(f"{args.store} is missing or empty, so there is nothing to compare with. --write stores the results")
    sources = args.sources or sorted(str(f.relative_to(ROOT)) for d in ("examples", "tests") for f in (ROOT / d).rglob("*.hence"))
    worse, better, moved, counts, rows = [], [], [], Counter(), {}
    with tempfile.TemporaryDirectory(prefix="hence-claims-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        folder, seconds = args.read or args.keep or tmp, 0 if args.read else args.seconds
        Path(folder).mkdir(parents=True, exist_ok=True)
        specs = read(sources, folder, seconds)
        total = sum(len(p["invariants"]) for p in specs.values())
        if not total:
            sys.exit("none of these sources has a rule, so nothing would be checked")
        chosen = {s: x for s, x in stored.items() if s in sources or not args.sources}
        if not args.write and (found := list(gaps(chosen, specs))):
            sys.exit("\n".join([*found, "Nothing was proved. Please store the results of these sources with --write SOURCE"]))
        for s, p in specs.items():
            if not args.write and len(stored.get(s, [])) != len(p["invariants"]):
                worse.append(f"{s}: has {len(p['invariants'])} rules and {len(stored.get(s, []))} stored results, please store them again")
        if args.stored:
            print("\n".join([*worse, f"{len(sources)} sources, {total} rules, {len(worse)} sources have changed"]))
            return bool(worse)
        # An open rule that nobody has tried must not look like a checked one.
        late = [s for s in specs if s in ON_REQUEST and s not in args.sources]
        for s in late:
            print(f"{s}: {len(specs.pop(s)['invariants'])} rules NOT CHECKED. They are only tried if you name this source")
        tasks = [(s, i) for s in specs for i in range(len(specs[s]["invariants"]))][k-1::n]
        for (s, i), (result, notes, spent) in zip(tasks, pool.map(lambda t: attempt(t[0], specs[t[0]], t[1], folder, seconds), tasks)):
            row = f"{specs[s]['invariants'][i]['line']} {result}"
            rows.setdefault(s, []).append(row)
            counts[result] += 1
            print(f"{s}: {row} ({spent:.0f} s)", *notes, sep="\n  ", flush=True)
            expected = dict(enumerate(stored.get(s, []))).get(i)
            # This is never an expected result.
            if result == "fault":
                worse.append(f"{s}: line {row}")
            elif not args.write and row != expected:
                # The line is there for the reader. A comment above a rule moves it and changes no result.
                same = expected and expected.split(" ", 1)[1] == result
                (moved if same else better if expected and rank(row) > rank(expected) else worse).append(
                    f"{s}: line {expected or 'without a stored result'} became {row}")
    if args.write:
        others = {s: x for s, x in stored.items() if (args.sources and s not in sources) or (s in ON_REQUEST and s not in rows)}
        args.store.write_text(json.dumps(dict(sorted({**others, **rows}.items())), indent=1) + "\n")
    for title, found in ("moved, please store it with --write", moved), ("better, please store it with --write", better), ("WORSE", worse):
        for x in found:
            print(f"{title}: {x}")
    print(f"{len(sources) - len(late)} sources, {sum(counts.values())} rules: {dict(counts)}, {len(worse)} worse, {len(better)} better")
    return bool(worse)


def rank(row):
    result = row.split(" ", 1)[1]
    return ORDER.index(result) if result in ORDER else len(ORDER)


if __name__ == "__main__":
    raise SystemExit(main())
