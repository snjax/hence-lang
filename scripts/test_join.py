"""Check a variable-supply AMM and reject both directions of rounding error."""
import argparse
from fractions import Fraction
from math import ceil
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_ast import initial_plan
from inventory_boot import creation
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit

CAP = 2**60 - 1


def scenarios(_):
    x, y, s = 100, 150, 100
    for dx, m in [(1, 1), (101, 101), (0, 1), (1, 0), (0, 0), (2**256 - 1, 1),
                  (0, 2**256 - 1), (0, CAP - 203), (0, 2), (1, 2)]:
        t = s + m
        value = Fraction(x * y, s**2)
        exact = value * t**2 / (x + dx)
        ok = x + dx <= CAP and t <= CAP and dx * s <= x * m and exact <= CAP
        if ok:
            reserve = ceil(exact)
            if s == 100:
                assert exact == Fraction(303, 2) and reserve == 152
                assert 101 * 151 > x * y and Fraction(101 * 151, 101**2) < value
            x, y, s = x + dx, reserve, t
            assert Fraction(x * y, s**2) >= value and 0 <= y - exact < 1
        state = dict(x=x, y=y, s=s)
        yield "mint", [dx, m], "success" if ok else "revert", None, state
        for method, result in zip(("reserveX", "reserveY", "totalShares"), (x, y, s)):
            yield method, [], "success", result, state


def bias(image, *, floor):
    # Immediately before DIV, replace (unit + target - 1) with target
    # or (unit + target). Keep instruction widths and stack depth intact.
    before = bytes.fromhex("60018183010304")
    after = bytes.fromhex("60008083010304" if floor else "60008183010304")
    assert image.runtime.count(before) == 1
    image.runtime = image.runtime.replace(before, after)


def faulty_scenarios(label):
    if label == "floor":
        yield "mint", [1, 1], "success", None, dict(x=101, y=151, s=101)
    else:
        yield "mint", [1, 1], "success", None, dict(x=101, y=152, s=101)
        yield "mint", [101, 101], "success", None, dict(x=202, y=305, s=202)


def main(gas):
    raw = sample("curves/Join")
    parsed = parse(raw)
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp) / "good"
        folder.mkdir()
        auto.prepare(folder, raw, parsed)
        if gas:
            measure("Join", raw, parsed, checked_image(folder, parsed),
                    literal(folder, "creation.hex", 49152), scenarios)
        audit(folder, raw, parsed, create=True)
        for floor, label in [(True, "floor"), (False, "overcharge")]:
            image = trial(Path(tmp) / label, f"Join with {label}", raw, reject=True,
                          fault=lambda image: bias(image, floor=floor))
            if gas:
                boot = initial_plan(parsed["ast"]["contract"], image.slots)
                init = creation(boot, image.slots, image.runtime, reject=image.reject)
                measure(label, raw, parsed, image, init, faulty_scenarios)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gas", action="store_true", help="also check calls and storage on Anvil")
    main(parser.parse_args().gas)
