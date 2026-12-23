"""Replay Stable bundles on fresh Cancun chains against the economics in design/legacy-evidence.md.

Supply the original directory, one or more edited directories, or both.
Example: python3 -B scripts/test_pool_settlement.py .work/Original --fee .work/Fee
Run the package verifier separately. These tests cover finite histories only.
"""
import argparse
import json
from math import isqrt
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bench"))
from linked_deploy import Package
from linked_stable import history
from run import chain, check_gas_schedule, toolchain
from stable import ABI, PAIRS, UNIT, Profile, boundary, quote
from v1 import amount as gas_used, words

# Expected coefficients come from the approved edits, never the candidate.
# Each tuple specifies m for the (m-1, m) curve, fee and admin denominators.
ORIGINAL = (6000, 2500, 2)
CASES = {
    "baseline": ORIGINAL, "local": ORIGINAL, "entity": ORIGINAL, "view": ORIGINAL,
    "fee": (6000, 2000, 2), "admin": (6000, 2500, 3),
    "curve": (3000, 2500, 2), "combined": (3000, 2000, 3),
}


def settlement(method, reserves, amount, m, fee_div, admin_div):
    """Bound D by the reserve sum, then solve for remaining output by integer sqrt."""
    i, j, k = PAIRS[method]
    x, y, z = reserves[i], reserves[j], reserves[k]
    total, w = x+y+z, 27*x*y*z

    def above(t):
        return t**4 >= (m*total - (m-1)*t)*w

    d = boundary(total, above)
    assert above(d) and not above(d-1)
    u = x + amount*UNIT[i]
    # Positive root of a*v^2 + b*v - d^4 = 0. Round up, including when b < 0.
    a = m*27*u*z
    b = (m*(u+z) - (m-1)*d)*27*u*z
    v = (isqrt(b*b + 4*a*d**4)-b)//(2*a)

    def safe(t):
        return d**4 <= (m*(u+t+z) - (m-1)*d)*27*u*t*z

    if not safe(v):
        v += 1
    assert 0 < v < y and safe(v) and not safe(v-1)
    gross, unit = y-v, UNIT[j]
    fee = gross//fee_div
    admin = fee//(admin_div*unit)
    paid = (gross-fee)//unit
    assert fee*fee_div <= gross < (fee+1)*fee_div
    assert admin*unit*admin_div <= fee < (admin+1)*unit*admin_div
    assert paid*unit+fee <= gross < (paid+1)*unit+fee
    assert safe(y-(paid+admin)*unit)
    return paid, admin


def check_abi(folder, getter):
    entries = json.loads((folder / "stable.abi.json").read_text())
    expected = {sig: ("nonpayable", ["uint256"]) for sig in ABI}
    expected["seed(uint256)"] = ("nonpayable", [])
    for sig in ("reserves(address)", "adminFees(address)", "totalShares()"):
        expected[sig] = ("view", ["uint256"])
    if getter:
        expected["providerAddress()"] = ("view", ["address"])
    events = {
        "Seed(address,uint256)": [True, False],
        "Exchange(address,address,address,uint256,uint256,uint256)": [True]*3 + [False]*3,
    }
    for item in entries:
        args = ",".join(arg["type"] for arg in item["inputs"])
        sig = f"{item['name']}({args})"
        if item["type"] == "event":
            assert item["anonymous"] is False
            assert events.pop(sig) == [arg["indexed"] for arg in item["inputs"]], sig
        else:
            assert item["type"] == "function", item
            outputs = [arg["type"] for arg in item["outputs"]]
            assert expected.pop(sig) == (item["stateMutability"], outputs), sig
    assert not expected and not events, (expected, events)


def run(case, folder):
    package = Package(folder)
    assert package.name == "Stable"
    getter = case in ("view", "combined")
    check_abi(folder, getter)
    swaps = {}
    original = {}

    def price(method, reserves, amount):
        # Replay the same inputs on the unedited benchmark model, maintaining
        # its own reserves once the two histories diverge.
        if not original:
            original.update(reserves)
        ref_paid, ref_admin = quote(method, original, amount)
        i, j, _ = PAIRS[method]
        original[i] += amount*UNIT[i]
        original[j] -= (ref_paid+ref_admin)*UNIT[j]
        paid, admin = settlement(method, reserves, amount, *CASES[case])
        label = method if method not in swaps else "large." + method
        assert label not in swaps
        swaps[label] = dict(amount=amount, paid=paid, admin=admin,
                            originalModelPaid=ref_paid, originalModelAdmin=ref_admin)
        return paid, admin

    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        h = Profile(rpc)
        deploy = package.deploy(h)
        pool = package.addresses["pool"]
        h.ids["providerAddress"] = rpc.keccak(b"providerAddress()")[:10]
        tx = h.tx(pool, h.data("providerAddress"))
        tx["from"] = h.other
        assert rpc.query(tx) == ((True, words(0)) if getter else (False, "0x"))
        gas, reverts = history(h, package.addresses, extended=True, price=price)
        assert rpc.query(tx) == ((True, words(h.owner)) if getter else (False, "0x"))
        if getter:
            h.check_abi("providerAddress", target=pool)
            receipt, calls = h.call(pool, "providerAddress", reply=words(h.owner))
            assert not calls and not receipt["logs"]
            gas["providerAddress"] = gas_used(receipt)

    assert set(PAIRS) <= swaps.keys() & reverts.keys()
    if CASES[case] == ORIGINAL:
        assert all(s["paid"] == s["originalModelPaid"] and s["admin"] == s["originalModelAdmin"]
                   for s in swaps.values())
    if case in ("fee", "combined"):
        assert swaps["swapAB"]["paid"] != swaps["swapAB"]["originalModelPaid"]
    if case in ("admin", "combined"):
        assert swaps["swapAB"]["admin"] != swaps["swapAB"]["originalModelAdmin"]
    if case in ("curve", "combined"):
        # A→B leaves the pool imbalanced before A→C.
        assert swaps["swapAC"]["paid"] != swaps["swapAC"]["originalModelPaid"]
    return dict(sha256=package.hashes, deploy=deploy, calls=gas, reverts=reverts, swaps=swaps)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run settlement tests with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("baseline", nargs="?", type=Path)
    for case in CASES:
        if case != "baseline":
            parser.add_argument("--" + case, type=Path)
    cases = {k: v for k, v in vars(parser.parse_args()).items() if v is not None}
    if not cases:
        parser.error("supply at least one Stable bundle")
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    results = {case: run(case, path) for case, path in cases.items()}
    if "baseline" in results:
        base = results["baseline"]["swaps"]
        for result in results.values():
            for label, row in result["swaps"].items():
                assert (row["amount"], row["originalModelPaid"], row["originalModelAdmin"]) == (
                    base[label]["amount"], base[label]["paid"], base[label]["admin"])
    print(json.dumps(results, indent=2))
