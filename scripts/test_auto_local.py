"""Entry captures for a local = ? constraint and its deployed result."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_affine import compile_ast, fail
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, trial
from test_auto_curves import scenarios, source
from test_property import rejected
from verify_auto import audit

COUNTER = b"""contract Counter {
  state accumulator, groups: Nat
  invariant accumulator <= 10000
  external add(count: Nat) {
    require count <= 10000 - accumulator
    let total = count + accumulator
    accumulator += count
    groups = ? { 3 * groups <= total && total < 3 * (groups + 1) }
  }
}"""


def negative():
    pair = source("TwoWay")
    for replacement in (b"", b" && width * b <= k + width"):
        fail(pair.replace(b" && width * b < k + width", replacement), "no independent")
    for edit in (b"k <= missing * b", b"k <= b &&", b""):
        rejected(lambda: parse(pair.replace(b"k <= width * b", edit)), "invalid dsl")


def wrong_rounding(image):
    # Change the -1 bias to -2. The contract-wide invariant still holds
    # for most inputs, but exact local rounding now fails at remainder one.
    prefix = bytes.fromhex("6001600154")
    assert image.runtime.count(prefix) == 1
    image.runtime = image.runtime.replace(prefix, bytes.fromhex("6002600154"))


def payouts(_):
    cap = 2**256 - 1
    paid = 0
    for units, assets, shares in [(1, 999, 2), (1, 1000, 2), (1, 1, 2), (0, 0, 1),
                                  (cap, cap, cap), (cap-1, cap-1, cap), (0, 1, 0), (2, 1, 1)]:
        ok = units <= shares and shares > 0
        if ok:
            paid = units * assets // shares
        state = dict(paid=paid)
        yield "redeem", [units, assets, shares], "success" if ok else "revert", None, state
        yield "payout", [], "success", paid, state


def redemption(base, linked, gas):
    raw = source("Redemption")
    parsed = parse(raw)
    folder = base / "Redemption"
    folder.mkdir()
    auto.prepare(folder, raw, parsed)
    image = checked_image(folder, parsed)
    assert not image.wide
    if gas:
        measure("Redemption", raw, parsed, image, literal(folder, "creation.hex", 49152), payouts)
    if linked:
        audit(folder, raw, parsed, create=True)
        ceiling = raw.replace(b"shares <= units", b"shares >= units").replace(b"max ?", b"min ?")
        trial(base / "overpay", "Redemption with ceiling", raw, candidate=ceiling, reject=True)
        # Without the share cap, the quotient itself can need two words.
        wide = raw.replace(b"where units <= shares", b"")
        assert trial(base / "wide", "Two-word maximum", wide).wide == {"paid": 1}
        # With explicit division, a static write can fail before the zero
        # divisor check. The generator must prove that path as well.
        direct = raw.replace(b"invariant paid * shares <= units * assets\n    paid = max ?",
                             b"paid = units * assets / shares")
        trial(base / "direct", "Explicit full-width floor", direct)


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    negative()
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        redemption(base, linked, gas)
        if linked:
            trial(base / "counter", "Captured affine total", COUNTER)
            bad = COUNTER.replace(b"groups + 1) }", b"groups + 1) && count <= 9999 }")
            assert compile_ast(parse(bad)).runtime == compile_ast(parse(COUNTER)).runtime
            trial(base / "false", "Extra unsatisfied postcondition", bad, reject=True)
            trial(base / "wrong", "Off-by-one in emitted numerator", source("TwoWay"),
                  fault=wrong_rounding, reject=True)
        measurements = []
        for name, fields in (("StoredBand", {"x", "y", "k", "width"}), ("TwoWay", {"x", "y"})):
            raw = source(name)
            data = parse(raw)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, raw, data)
            image = checked_image(folder, data)
            assert set(image.slots) == fields and not image.derived
            init = literal(folder, "creation.hex", 49152)
            print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
            if gas:
                measurements.append(measure(name, raw, data, image, init, lambda _: scenarios("TwoWay")))
            if linked:
                audit(folder, raw, data, create=True)
                if name == "TwoWay":
                    from property_proof import prove
                    prove(raw, b"x * y", package=folder)
        if gas:
            before, after = [g["weighted"] for g in measurements]
            assert after["deploy"] < before["deploy"]
            assert after["success"] < before["success"]
            assert after["revert"] <= before["revert"]
            print("Savings", {k: before[k] - after[k] for k in before})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay packages, history and negative controls")
    parser.add_argument("--gas", action="store_true", help="compare identical Anvil workloads")
    args = parser.parse_args()
    main(args.linked, args.gas)
