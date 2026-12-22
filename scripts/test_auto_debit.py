"""Check delayed debit equations after a division or a positive guard."""
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_proof import POSITIVE_DEBIT
from test_auto import WORK, auto, trial
import verify_auto as check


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


GUARDED = b"""contract Single {
  state pot, paid, fees: UInt
  constructor() { pot = 30 }
  invariant pot + paid + fees == 30

  external release(amount: UInt) {
    require amount > 0
    require amount <= pot
    pot -= amount
    paid += amount - (amount / 5)
    fees = ?
  }
}
"""


def guarded(folder):
    folder.mkdir()
    parsed = check.parse(GUARDED, direct=True)
    auto.prepare(folder, GUARDED, parsed)
    cert = check.audit(folder, GUARDED, parsed, create=True)
    marker = POSITIVE_DEBIT.encode()
    assert marker in cert[2] and check.evidence(folder, GUARDED, parsed) == cert
    # Removing only the marker must not turn a modified proof into a
    # legacy package. The complete local reconstruction still has to match.
    (folder / "AutoProof.lean").write_bytes(cert[2].replace(marker, b""))
    try:
        check.evidence(folder, GUARDED, parsed)
    except ValueError as exc:
        assert "proof differs" in str(exc), exc
    else:
        raise AssertionError("accepted altered proof")


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        guarded(base / "guarded")
        trial(base / "payout", "Leading division and commuted denominator", PAYOUT)
        # With scale = 1000 the initial 100 drops to 10.
        trial(base / "too_high", "Invalid lower bound", PAYOUT.replace(
            b"0 < reserve", b"10 < reserve"), reject=True)


if __name__ == "__main__":
    main()
