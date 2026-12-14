"""Check stack schedules against the literal scalar program, including a wrong SWAP."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, sample, trial


def mutate_depth(image):
    # Preserve stack height and valid instruction boundaries. A different
    # live operand changes the debit, so the arithmetic proof must fail.
    arm = bytes.fromhex("91035f55")
    assert image.runtime.count(arm) == 1
    image.runtime = image.runtime.replace(arm, bytes.fromhex("90035f55"))


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        edited = sample("Allocation").replace(b"10000", b"12345").replace(b"allocate", b"split")
        image = trial(base / "edited", "Shared remainder", edited)
        assert image.runtime.count(bytes.fromhex("602435")) == 1
        trial(base / "swap", "Incorrect SWAP depth", edited, reject=True, fault=mutate_depth)
