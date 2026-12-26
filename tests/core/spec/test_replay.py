#!/usr/bin/env python3
"""Check the simulator against the semantics. Every run of a contract in the
scenarios of test_pools.py and in the ones below is recorded with its state,
calls, chosen numbers and result, and scripts/core_replay.lean tests it with a
proved checker (Hence/Core/Spec/Replay.lean).
Run after `lake build Hence.Core.Spec.Export Hence.Core.Spec.Replay`.
Usage: test_replay.py [STEPS] [SEED]"""
import contextlib, copy, io, json, random, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path
import test_pools
from simulate import ROOT, Revert, Stuck, World, load

OWNER, ALICE, BOB = 11, 12, 13
VAULT = "tests/core/spec/Vault.hence"
# A rule of the vault and a false one in its place.
FALSE_RULES = [
    ("each a: Account, a.units <= limit", "each a: Account, a.units <= 5"),
    ("nondecreasing((assets + 1) / (supply + 1))", "nondecreasing((supply + 1) / (assets + 1))"),
    ("lent <= assets", "lent < assets"),
]
# A contract that asks itself. A view closes nothing, so its own views answer. Other methods close everything.
MIRROR = """contract Mirror {
  interface Counts { view count(): UInt }
  endpoint Counter using Counts
  state n: uint256
  external view count() = n
  external view twice(of: Counter) { let k = call of.count() return 2 * k }
  external add(of: Counter) { let k = call of.count() n += 1 + k }
}
"""

# Three ways to fail. The caller sees no data for the last two, but only `invalid` takes all gas.
FAILING = """contract Failing {
  state x: uint256
  external f(i: uint256) { require i < 9 else "large" require i < 7 else invalid require i < 5 x = i }
}
"""

# A contract that fails in every way, and one that passes on what the other says, or says something of its own.
RELAY = """contract Relay {
  interface Asks { ask(uint256, address): uint256 }
  endpoint Other using Asks
  error Low(uint256, address)
  state n: uint256
  external ask(k: uint256, of: Other): uint256 {
    require k != 1 else "one"
    require k != 2 else Low(k, caller)
    require k != 3
    require k != 4 else invalid
    n += 1
    if k > 9 {
      let x = call of.ask(k - 10, of) else its reason
      return x + 1
    }
    return k
  }
  external own(k: uint256, of: Other): uint256 {
    let x = call of.ask(k, of) else Low(k, of)
    return x
  }
}
"""


def failing():
    with tempfile.NamedTemporaryFile("w", suffix=".hence") as file:
        file.write(FAILING)
        file.flush()
        w = World()
        a = w.deploy(load(file.name), OWNER)
        for n in 3, 6, 8, 9:
            with contextlib.suppress(Revert):
                w.call(ALICE, a, "f", n)
        runs = [r for r in World.records if r["spec"] == file.name]
        other = {json.dumps(None): ["invalid"], json.dumps(["invalid"]): None}
        changed = [{**r, "result": ["fail", other.get(json.dumps(r["result"][1]), r["result"][1])]} if r["result"][0] == "fail" else r for r in runs]
        return [r["result"][1] for r in runs if r["result"][0] == "fail"], *(check(x).splitlines()[-1] for x in (runs, changed))


def relay():
    """What a contract says if the one that it asks fails. Behind two stages the reason is the same."""
    with tempfile.NamedTemporaryFile("w", suffix=".hence") as file:
        file.write(RELAY)
        file.flush()
        spec, w, ends = load(file.name), World(), []
        a, b, c = (w.deploy(spec, OWNER) for _ in range(3))
        for name, k in [("ask", k) for k in (0, 1, 2, 3, 4, 10, 11, 12, 13, 14)] + [("own", k) for k in (0, 1, 3, 11)]:
            try:
                ends.append(w.call(OWNER, a, name, k, b))
            except Revert as e:
                ends.append(e.why)
        # Nobody is at the address 99.
        for name in "ask", "own":
            try:
                ends.append(w.call(OWNER, c, name, 10, 99))
            except Revert as e:
                ends.append(e.why)
        records = World.records
        wrong = [copy.deepcopy(r) for r in records if r["result"][0] == "fail" and r["result"][1] and r["result"][1][0] == "passed" and r["result"][1][1]]
        for r in wrong:
            r["result"][1][1] = "00" + r["result"][1][1][2:]
        return ends, check(records), check(wrong).splitlines()[-1]


WORD = "{:064x}".format
# Error(string) with the text "one", and Low(uint256, address) with 2 and the contract that asks, the first one of the world + 1.
ONE = "08c379a0" + WORD(32) + WORD(3) + b"one".hex().ljust(64, "0")
LOW = "10e5227e" + WORD(2) + WORD(1000001)


def mirror():
    """What a contract answers to itself, and to another contract that it asks."""
    with tempfile.NamedTemporaryFile("w", suffix=".hence") as file:
        file.write(MIRROR)
        file.flush()
        spec = load(file.name)
        w = World()
        a, b = w.deploy(spec, OWNER), w.deploy(spec, OWNER)
        w.call(OWNER, a, "add", b)
        w.call(OWNER, b, "add", a)
        ends = [w.call(OWNER, x, "twice", y) for x in (a, b) for y in (a, b)]
        try:
            ends.append(w.call(OWNER, a, "add", a))
        except Revert:
            ends.append(None)
        return ends, check(World.records)


def vault(steps, rng, source=VAULT):
    """Windows, conditions about every account, a fraction that never falls, unknown fields and errors with data."""
    bank, client = load(source), load("tests/core/spec/Client.hence")
    ends = Counter()
    for _ in range(max(1, steps // 40)):
        w = World()
        for user in (OWNER, ALICE, BOB):
            w.ether[user] = 10**32
        lender = w.deploy(bank, OWNER)
        borrower = w.deploy(client, OWNER, lender)
        w.call(OWNER, borrower, "receive", value=10**20)
        for _ in range(40):
            user, n = rng.choice([ALICE, BOB]), rng.choice([0, 1, 7, 10**9, rng.randrange(10**24), 2 * 10**30])
            held = w.call(user, lender, "unitsOf", user)
            assets = w.at[lender].state.get(("assets", ()), 0)
            name, who, target, args, value = rng.choice([
                ("deposit", user, lender, [], n), ("deposit", user, lender, [], n),
                ("withdraw", user, lender, [rng.choice([held, held // 2, held + 1])], 0),
                ("give", user, lender, [rng.choice([ALICE, BOB, OWNER]), rng.choice([held, held // 3, held + 1])], 0),
                ("start", user, borrower, [rng.choice([0, 1, assets // 2, assets, assets + 1])], 0),
                ("plan", user, borrower, [rng.choice([0, 0, 5]), int(rng.random() < 0.8), int(rng.random() < 0.2)], 0),
                ("repay", user, lender, [], n), ("borrow", user, lender, [user, n], 0),
                ("root", user, lender, [n], 0), ("quotient", user, lender, [n * 6, rng.choice([2, 3])], 0),
                ("afford", user, lender, [n, rng.choice([0, 1, 10**5])], 0)])
            try:
                w.call(who, target, name, *args, value=value)
                ends[name, "succeeds"] += 1
            except Revert:
                ends[name, "fails"] += 1
    return ends


def spoiled(records, rng):
    """Records with one wrong number. The checker has to refuse all of them."""
    out = []
    for r in rng.sample(records, min(len(records), 400)):
        r = copy.deepcopy(r)
        spots = [("choices", k) for k, n in enumerate(r["choices"]) if n is not None]
        if r["result"][0] == "done":
            spots += [("state", k) for k in range(len(r["result"][1]))] + [("values", k) for k in range(len(r["result"][2]))]
            spots += [("logs", k) for k in range(len(r["result"][3]))]
        if not spots:
            continue
        kind, k = rng.choice(spots)
        step = rng.choice([-1, 1])
        if kind == "choices":
            r["choices"][k] = abs(r["choices"][k] + step)
        elif kind == "state":
            r["result"][1][k][2] += 1
        elif kind == "values":
            r["result"][2][k] += 1
        else:
            r["result"][3][k][1][-1] += 1
        out.append(r)
    return out


def false_rules(records, steps):
    """The simulator and the checker have to notice a rule that does not hold."""
    runs, failures = [r for r in records if r["spec"] == VAULT], []
    for rule, wrong in FALSE_RULES:
        with tempfile.NamedTemporaryFile("w", suffix=".hence") as file:
            text = (ROOT / VAULT).read_text()
            assert rule in text
            file.write(text.replace(rule, wrong))
            file.flush()
            refused = check([{**r, "spec": file.name} for r in runs]).splitlines()[-1]
            try:
                vault(steps, random.Random(1), file.name)
                failures.append(f"the simulator accepts {wrong}")
            except Stuck:
                pass
        print(f"with the false rule {wrong}: {refused}")
        if refused.endswith(", 0 do not"):
            failures.append(f"the checker accepts {wrong}")
    return failures


def check(records):
    lines, known = [], set()
    for r in records:
        if r["spec"] not in known:
            known.add(r["spec"])
            lines.append({"spec": r["spec"], "file": r["spec"]})
        lines.append(r)
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl") as file:
        file.write("\n".join(map(json.dumps, lines)))
        file.flush()
        run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_replay.lean", file.name],
                             cwd=ROOT, capture_output=True, text=True)
    if run.stderr:
        raise SystemExit(run.stderr)
    return run.stdout.strip()


def main():
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 160
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    World.records = []
    asked, fails = mirror(), failing()
    World.records = []
    passed = relay()
    records = World.records = []
    ends = vault(5 * steps, rng)
    print("vault:", {", ".join(k): n for k, n in sorted(ends.items())})
    # `borrow` by a person fails because a person has no code.
    assert min(ends[k, e] for k in ("deposit", "withdraw", "give", "start", "repay", "afford") for e in ("succeeds", "fails")
               if (k, e) not in {("repay", "succeeds")}) > 0, "a case never happened"
    with contextlib.redirect_stdout(io.StringIO()):
        for scenario in (test_pools.slice_, test_pools.three_pool, test_pools.leave, test_pools.uniswap):
            scenario(steps, rng)
    World.records = None
    unique = list({json.dumps(r, sort_keys=True): r for r in records}.values())
    kinds = Counter((r["door"][0], r["result"][0]) for r in unique)
    print(f"{len(unique)} different runs of {len({r['spec'] for r in unique})} contracts:", dict(kinds))
    print("  chosen numbers:", sum(len(r["choices"]) for r in unique), " calls:", sum(len(r["calls"]) for r in unique),
          " windows:", sum(c["window"] is not None for r in unique for c in r["calls"]))
    verdict = check(unique)
    print(verdict)
    wrong = spoiled(unique, rng)
    refused = check(wrong).splitlines()[-1]
    print(f"with one wrong number: {refused}")
    failures = false_rules(unique, 5 * steps)
    if asked[0] != [2, 4, 2, 4, None] or not asked[1].endswith(", 0 do not"):
        failures.append(f"a contract that asks itself: {asked}")
    if fails != ([None, ["invalid"], ["text", "large"]], "5 runs agree with the semantics, 0 do not", "3 runs agree with the semantics, 2 do not"):
        failures.append(f"three reasons to fail: {fails}")
    said = [["text", "one"], ["error", "Low", [2, OWNER]], None, ["invalid"]]
    if passed[0] != [0, *said, 1, *(["passed", x] for x in (ONE, LOW, "", "")), 0, *(["error", "Low", [k, 1000002]] for k in (1, 3, 11)),
                     ["passed", ""], ["error", "Low", [10, 99]]] \
            or not passed[1].endswith(", 0 do not") or passed[2] != "0 runs agree with the semantics, 2 do not":
        failures.append(f"what another contract says: {passed}")
    for f in failures:
        print("FAIL", f)
    return bool(failures) or not (verdict.endswith(", 0 do not") and refused == f"0 runs agree with the semantics, {len(wrong)} do not")


if __name__ == "__main__":
    sys.exit(main())
