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
    prefix = bytes.fromhex("60016001548202")
    assert image.runtime.count(prefix) == 1
    image.runtime = image.runtime.replace(prefix, bytes.fromhex("60026001548202"))


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    negative()
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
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
