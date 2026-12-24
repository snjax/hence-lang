"""Check scalar tuning, gas receipts, constructor inputs and selection replay."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import auto_tune
import auto_workload
from verify_auto import ROOT, WORK, audit, obj, parse

EXAMPLES = ROOT / "examples/auto"
SOURCE = EXAMPLES / "Redemption.hence"
PROFILE = EXAMPLES / "Redemption.workload.json"
BENCH = ROOT / "bench/results"


def rejected(action, expected):
    try:
        action()
    except ValueError as error:
        assert expected in str(error), (expected, error)
    else:
        raise AssertionError(f"accepted invalid input, expected {expected}")


def score(report):
    profile = report["profile"]
    for result in report["candidates"].values():
        total = dict(deploy=profile["deployWeight"] * result["deploy"], success=0, revert=0)
        for key in report["sequence"]:
            outcome = report["observed"]["calls"][key]["result"]
            total[outcome] += result["gas"][key] * profile["calls"][key]["weight"]
        assert result["weighted"] == total and sum(total.values()) == result["total"]
    best = report["candidates"][report["winner"]]
    assert (best["total"], best["runtimeBytes"]) == min(
        (v["total"], v["runtimeBytes"]) for v in report["candidates"].values())
    return best


LOTS = b"""contract Lots {
  state tickets: Nat
  constructor() { tickets = 400 }
  error Exhausted(Nat)
  external take(n: Nat) {
    require 0 < n
    require n <= tickets else Exhausted(n)
    tickets -= n
  }
  external capped(n: Nat, limit: Nat) {
    require n <= limit
    require n <= tickets else Exhausted(n)
    tickets -= n
  }
  external debit(n: Nat, authorized: bool) {
    require authorized == true
    require n <= tickets else Exhausted(n)
    tickets -= n
  }
}
"""


def shared_tails(linked, *, typed):
    raw = LOTS
    if typed:
        raw = raw.replace(b"error Exhausted(Nat)", b"error Exhausted(Nat) error Zero()")
        raw = raw.replace(b"require 0 < n", b"require 0 < n else Zero()")
    parsed = parse(raw)
    calls = [dict(name=name, method=method, args=args, expect=outcome) for name, method, args, outcome in (
        ("first", "take", [1], "success"), ("limit", "capped", [5, 4], "revert"),
        ("second", "capped", [10, 15], "success"), ("third", "debit", [4, True], "success"),
        ("zero", "take", [0], "revert"), ("large", "take", [1000], "revert"),
        ("denied", "debit", [3, False], "revert"), ("missing", "capped", [1000, 1000], "revert"),
        ("empty", "debit", [1000, True], "revert"))]
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        winner, report = auto_tune.select(root, raw, parsed, obj(dict(version=1, calls=calls)))
        check_shared(report, inverted=typed)
        if linked:
            from test_auto import trial
            audit(winner, raw, parsed, create=True, gas=True)

            def wrong(image):
                if typed:
                    # The branch must still emit the original error. Flip
                    # its selector in the relocated fallthrough block.
                    pattern = rb"\x80\x60.\x57\x5b\x63"
                    target, = re.finditer(pattern, image.runtime, flags=re.DOTALL)
                    pc = target.end()
                    image.runtime = (image.runtime[:pc] + bytes([image.runtime[pc] ^ 1])
                                     + image.runtime[pc+1:])
                else:
                    # Reverse the inventory comparison at the shared target.
                    marker = bytes.fromhex("5b5f54808211")
                    assert image.runtime.count(marker) == 1
                    image.runtime = image.runtime.replace(marker, marker[:-1] + b"\x10")

            trial(root/"wrong", "Incorrect shared check", raw, fault=wrong, router="grouped",
                  reject=True, tails=True, reason="errorBlock code" if typed else "omega could not prove")


def check_shared(report, *, inverted):
    score(report)
    label = report["winner"].removesuffix("-value").removesuffix("-filtered")
    assert label.endswith("-tail")
    shared = report["candidates"][label]
    plain = report["candidates"][label.removesuffix("-tail")]
    assert shared["runtimeBytes"] < plain["runtimeBytes"] and shared["deploy"] < plain["deploy"]
    diff = sum(shared["gas"].values()) - sum(plain["gas"].values())
    assert diff < 0 if inverted else diff > 0
    assert shared["total"] < plain["total"]


def reject_imported_access():
    bench = json.loads((BENCH / "denials.json").read_bytes())
    call = bench["Redemption"]["cases"]["initial"]
    for access in ([], [dict(address="0x" + "ff" * 20, storageKeys=[])]):
        call["accessList"] = access
        rejected(lambda: auto_workload.imported(obj(bench), "Redemption"), "accessList")


def scenarios():
    raw = SOURCE.read_bytes()
    parsed = parse(raw)
    users = ["0x"+f"{i:040x}" for i in range(10)]

    def invalid(data, expected):
        rejected(lambda: auto_workload.decode(data, parsed, users, raw), expected)

    invalid(b'{"version":1,"version":1,"calls":[]}', "Duplicate")
    invalid(obj({"version": 1, "deployWeight": 0, "calls": []}), "positive")
    invalid(obj({"version": 1, "calls": [], "creator": 10}), "creator")
    for item, msg in ((dict(method="absent"), "unknown"), (dict(method="redeem", args=[True]), "uint256"),
                      (dict(input="0xa"), "hex"), (dict(input="0x", method="available"), "combined"),
                      (dict(input="0x", wieght=2), "field"), (dict(input="0x", weight=-1), "weight")):
        invalid(obj(dict(version=1, calls=[item])), msg)
    sample = (BENCH / "denials.json").read_bytes()
    archive = json.loads(sample)["Redemption"]
    recorded = auto_workload.imported(sample, "Redemption")
    rejected(lambda: auto_workload.decode(recorded, parsed, users, raw+b" "), "different source")

    def profile(data, declaration=raw, ast=parsed):
        with TemporaryDirectory(dir=WORK) as tmp:
            _, report = auto_tune.select(Path(tmp), declaration, ast, data)
            best = score(report)
            print(f"{report['winner']} {best['total']} gas")
            return report, best

    # A report must account for both the extra deployment bytes and the
    # guard on successful calls. Keep the identical trace for both profiles.
    cap = (EXAMPLES / "affine/Batches.hence").read_bytes().replace(b"10000", b"4093")
    cap_ast = parse(cap)
    calls = [dict(name="accepted", method="deliver", args=[4093], expect="success"),
             dict(name="over", method="deliver", args=[4094], expect="revert"),
             dict(name="full", method="deliver", args=[1], expect="revert")]

    def tune():
        return profile(obj(dict(version=1, calls=calls)), cap, cap_ast)

    rejected_often, guarded = tune()
    ordinary = rejected_often["candidates"][rejected_often["winner"].removesuffix("-preflight")]
    assert guarded["deploy"] > ordinary["deploy"] and guarded["total"] < ordinary["total"]
    assert guarded["gas"]["over"] + 2000 < ordinary["gas"]["over"]
    calls[0]["weight"] = 1000
    accepted_often, direct = tune()
    assert accepted_often["observed"] == rejected_often["observed"]
    assert direct["gas"]["accepted"] < guarded["gas"]["accepted"]
    calls[1]["weight"] = 0
    silent, _ = tune()
    assert not any(label.endswith("-preflight") for label in silent["candidates"])

    # A binary limit can make two narrow checks smaller than a single
    # literal cap. Distinguish an exact fill, an overflowing sum, a large
    # input and a sum that would wrap without the first guard.
    limit = 2**112 - 1
    for name, method in (("Boundary", "increase"), ("ProductBand", "sell")):
        curve = (EXAMPLES / "curves" / (name + ".hence")).read_bytes()
        cases = [dict(name=label, method=method, args=[amount], expect=expected)
                 for label, amount, expected in (
                     ("fill", limit - 1_000_000, "success"), ("sum", 1, "revert"),
                     ("over", limit + 1, "revert"), ("wrap", 2**256 - 1, "revert"))]
        report, compact = profile(obj(dict(version=1, calls=cases)), curve, parse(curve))
        baseline = report["candidates"]["default"]
        assert compact["deploy"] < baseline["deploy"] and compact["total"] < baseline["total"]
        assert all(compact["gas"][k] + 2000 < baseline["gas"][k] for k in ("over", "wrap"))
        assert all(tx["state"]["fields"]["x"] == limit for tx in report["observed"]["calls"].values())

    report, best = profile(recorded)
    check_shared(report, inverted=True)
    # The same transactions, with much more weight on calls. The unshared
    # code now wins even though it costs more to deploy.
    frequent = json.loads(recorded)
    for call in frequent["calls"]:
        call["weight"] = 100
    hot, direct = profile(obj(frequent))
    assert hot["observed"] == report["observed"]
    alternative = hot["candidates"][hot["winner"] + "-tail"]
    assert direct["deploy"] > alternative["deploy"] and direct["total"] < alternative["total"]
    assert report["sequence"] == list(archive["cases"])
    for name, record in archive["measurements"].items():
        if name == "before":
            continue
        plan = report["candidates"]["default" if name == "after" else name]
        assert plan["gas"] == record["gas"] and plan["deploy"] == record["deploy"]
        assert plan["runtimeSHA256"] == record["runtime_sha256"]
    assert best["total"] < report["candidates"]["default"]["total"]
    assert best["total"] < min(row["deploy"] + sum(row["gas"].values())
                                for row in archive["references"])
    scalar_bench = (BENCH / "auto.json").read_bytes()
    for name in ("Allocation", "Reserve"):
        recorded = auto_workload.imported(scalar_bench, name)
        other = (EXAMPLES / f"{name}.hence").read_bytes()
        result, _ = profile(recorded, other, parse(other))
        default = result["candidates"]["default"]
        history = json.loads(scalar_bench)[name]["measurements"]
        baseline = next(row for row in history if "auto" in row["labels"])
        assert default["gas"] == baseline["gas"] and default["deploy"] == baseline["deploy"]
    example, weighted = profile(PROFILE.read_bytes())
    assert weighted["gas"]["empty"] + 2000 < example["candidates"]["default"]["gas"]["empty"]
    assert best["runtimeSHA256"] != weighted["runtimeSHA256"]
    counterfactual = json.loads(PROFILE.read_bytes())
    for item in counterfactual["calls"]:
        item["weight"] = 0
    cold, launch = profile(obj(counterfactual))
    assert launch["total"] == launch["deploy"] < weighted["deploy"]
    assert cold["observed"] == example["observed"]
    counterfactual["calls"][0]["expect"] = "revert"
    rejected(lambda: profile(obj(counterfactual)), "expected outcome")

    def user(i):
        return {"account": i}

    data = obj(dict(version=1, creator=3, constructor=[user(1), 314, user(2)], calls=[
        dict(name="denied", method="redirect", args=[user(4)], sender=3, expect="revert"),
        dict(name="ok", method="redirect(address)", args=[user(4)], sender=1, expect="success"),
        dict(name="read", method="treasury", output="0x"+"00"*12+report["accounts"][4][2:])]))
    raw = (EXAMPLES / "Treasury.hence").read_bytes()
    treasury, _ = profile(data, raw, parse(raw))
    values = treasury["observed"]["initial"]["fields"]
    assert values["founder"] == int(report["accounts"][3], 16) and values["funds"] == 314
    raw = (EXAMPLES / "Authority.hence").read_bytes()
    authority, _ = profile(obj(dict(version=1, calls=[
        dict(name="claim", method="claim", expect="success"),
        dict(name="denied", method="rotate", args=[user(1), False], expect="revert"),
        dict(name="rotate", method="rotate", args=[user(1), True], expect="success")])), raw, parse(raw))
    assert [len(authority["observed"]["calls"][k]["logs"]) for k in authority["sequence"]] == [1, 0, 1]


def replay():
    with TemporaryDirectory(dir=WORK) as tmp:
        target = Path(tmp) / "delivery"
        report = target.with_suffix(".gas.json")

        def cli(action, *more, reject=None):
            proc = subprocess.run([sys.executable, "scripts/hence_alpha.py", action, SOURCE, target,
                                   "--engine", "auto", "--workload", PROFILE, *more],
                                  cwd=ROOT, capture_output=True, text=True)
            if reject:
                assert proc.returncode and reject in proc.stderr, proc.stdout + proc.stderr
            else:
                assert proc.returncode == 0 and "Verified Redemption manifest" in proc.stdout, (
                    proc.stdout + proc.stderr)

        cli("build", "--router", "linear", reject="--workload requires auto")
        cli("build")
        cli("verify")
        score(json.loads(report.read_bytes()))
        # The packing check parses the runtime before the fresh search.
        # Exercise both malformed hex and a valid but different deployment.
        runtime = target / "runtime.hex"
        original = runtime.read_bytes()
        runtime.write_bytes(original.rstrip() + b"00\n")
        cli("verify", reject="selection does not match delivered runtime.hex")
        runtime.write_bytes(original)
        for file, reason in ((report, "report differs"), (runtime, "Invalid runtime.hex"),
                             (target / "AutoProof.lean", "proof")):
            original = file.read_bytes()
            file.write_bytes(original+b"\n")
            cli("verify", reject=reason)
            file.write_bytes(original)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also rebuild and replay a fresh package")
    args = parser.parse_args()
    reject_imported_access()
    scenarios()
    shared_tails(args.linked, typed=False)
    shared_tails(args.linked, typed=True)
    if args.linked:
        replay()
    print("Scalar workloads passed")
