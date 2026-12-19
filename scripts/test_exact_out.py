"""Verify the exact-output conversion and check both edges of the rounding band."""
import argparse
from tempfile import TemporaryDirectory
from pathlib import Path

from auto_ast import initial_plan
from inventory_boot import creation
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit

CAP = 2**112 - 1
WAD = 10**18
RATE = 10375 * WAD // 10000


def scenarios(label):
    owed = 0
    adjustment = {"floor": 0, "extra": WAD}.get(label, WAD - 1)
    for raw, rate in [(40, RATE), (80, RATE), (WAD + 79, RATE), (WAD + 80, RATE),
                      (0, 1), (1, 1), (CAP, CAP), (CAP + 1, 1), (1, CAP + 1), (1, 0)]:
        ok = raw <= CAP and 0 < rate <= CAP
        if ok:
            owed = (raw * rate + adjustment) // WAD
            if raw in (40, 80):
                before = 800 * rate // WAD
                after = (800 - raw) * rate // WAD
                assert (before, after) == (830, 788 if raw == 40 else 747)
                if label == "floor":
                    assert owed == (41 if raw == 40 else 83)
                elif label == "extra":
                    assert owed == (42 if raw == 40 else 84)
                else:
                    assert owed == before - after
            if label == "ExactOut":
                assert raw * rate <= owed * WAD < raw * rate + WAD
        state = {"scaledOut": owed}
        yield "quote", [raw, rate], "success" if ok else "revert", None, state
        yield "normalized", [], "success", owed, state


def bias(image, n):
    # Keep PUSH8, ADD and the divisor intact. Change only the bias.
    def push(value):
        return bytes([0x67]) + value.to_bytes(8, "big") + bytes([0x01])
    assert image.runtime.count(push(WAD - 1)) == 1
    image.runtime = image.runtime.replace(push(WAD - 1), push(n))


def main(gas):
    raw = sample("curves/ExactOut")
    parsed = parse(raw)
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)/"good"
        folder.mkdir()
        auto.prepare(folder, raw, parsed)
        if gas:
            measure("ExactOut", raw, parsed, checked_image(folder, parsed),
                    literal(folder, "creation.hex", 49152), scenarios)
        audit(folder, raw, parsed, create=True)
        for label, adjustment in [("floor", 0), ("extra", WAD)]:
            image = trial(Path(tmp)/label, "ExactOut with " + label, raw,
                          fault=lambda image: bias(image, adjustment), reject=True)
            if gas:
                boot = initial_plan(parsed["ast"]["contract"], image.slots)
                init = creation(boot, image.slots, image.runtime, reject=image.reject)
                measure(label, raw, parsed, image, init, scenarios)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gas", action="store_true", help="also check calls and storage on Anvil")
    main(parser.parse_args().gas)
