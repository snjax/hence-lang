"""Check a leading division before debit, including reversion and static entry."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, trial


PAYOUT = b"""contract Payout {
  state reserve: Nat
  constructor() { reserve = 100 }
  invariant 0 < reserve
  invariant reserve <= 1000

  external withdraw(scale: Nat) {
    let due = scale * reserve / (reserve + scale)
    require scale <= 1000
    reserve -= due
    return due
  }
}
"""


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        trial(base / "payout", "Leading division and commuted denominator", PAYOUT)
        # With scale = 1000 the initial 100 drops to 10.
        trial(base / "too_high", "Invalid lower bound", PAYOUT.replace(
            b"0 < reserve", b"10 < reserve"), reject=True)


if __name__ == "__main__":
    main()
