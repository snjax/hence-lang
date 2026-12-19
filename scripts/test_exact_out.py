"""Check the exact-output example used in the documentation and on the homepage."""
import argparse
from tempfile import TemporaryDirectory
from pathlib import Path

from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit

CAP = 2**112 - 1
UNIT = 10**18
SCALE = 10_000


def scenarios(_):
    owed = 0
    for raw, rate in [(UNIT + 79, 10_375), (UNIT + 80, 10_375), (0, 1), (1, 1),
                      (CAP, CAP), (CAP + 1, 1), (1, CAP + 1), (1, 0)]:
        ok = raw <= CAP and 0 < rate <= CAP
        if ok:
            full, remainder = divmod(raw * rate, SCALE)
            owed = full + bool(remainder)
        yield "quote", [raw, rate], "success" if ok else "revert", None, {"owed": owed}
        yield "normalized", [], "success", owed, {"owed": owed}


def round_down(image):
    # Keep width and stack effects. The bias before DIV changes from 9999 to 0.
    bias = b"\x61" + (SCALE - 1).to_bytes(2, "big") + b"\x01"
    assert image.runtime.count(bias) == 1
    image.runtime = image.runtime.replace(bias, b"\x61\x00\x00\x01")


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
        trial(Path(tmp)/"floor", "ExactOut with a rounded-down liability",
              raw, fault=round_down, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gas", action="store_true", help="also check calls and storage on Anvil")
    main(parser.parse_args().gas)
