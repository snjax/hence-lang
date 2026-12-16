"""Compile sum-constrained field updates and compare with explicit transfers."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, sample, trial

from verify_auto import ROOT, parse
sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast


EXPLICIT = b"""contract Totals {
  entity Wallet(owner: address) { balance: Nat }
  state supply: Nat
  invariant sum(Wallet.balance) = supply

  external earn(amount: Nat) {
    let src = Wallet(msg.sender)
    require amount <= (2^256 - 1) - supply
    supply += amount
    src.balance += amount
  }

  external transfer(to: Wallet, amount: Nat) {
    let src = Wallet(msg.sender)
    require amount <= src.balance
    src.balance -= amount
    to.balance += amount
  }
}
"""


def main():
    inferred = EXPLICIT.replace(b"src.balance += amount", b"src.balance = ?")
    credit = inferred.replace(b"to.balance += amount", b"to.balance = ?")
    debit = inferred.replace(b"src.balance -= amount", b"src.balance = ?")
    explicit = compile_ast(parse(EXPLICIT))
    # Compare the entire dispatch, including distinct and equal owner arms.
    for source in (credit, debit, credit.replace(b"balance", b"points").replace(b"supply", b"issued")):
        image = compile_ast(parse(source))
        assert image.runtime == explicit.runtime
    # A change in the total can also scale a mint.
    scaled = (EXPLICIT.replace(b"= supply\n", b"= supply * 2\n  invariant supply <= 2^255 - 1\n")
              .replace(b"2^256", b"2^255")
              .replace(b"src.balance += amount", b"src.balance += amount * 2"))
    minted = scaled.replace(b"src.balance += amount * 2", b"src.balance = ?")
    assert compile_ast(parse(minted)).runtime == compile_ast(parse(scaled)).runtime
    for source in (
        credit.replace(b"invariant sum(Wallet.balance) = supply", b""),
        credit.replace(b"src.balance -= amount", b"src.balance = ?"),
        credit.replace(b"balance: Nat", b"balance: Nat held: Nat").replace(b"to.balance", b"to.held"),
    ):
        parsed = parse(source)
        try:
            compile_ast(parsed)
        except ValueError as ex:
            if "no independent affine equation" not in str(ex):
                raise
        else:
            raise AssertionError(f"underdetermined field compiled: {source!r}")
    print(f"Both inferred transfers match all {len(explicit.runtime)} bytes. Ambiguous updates rejected.")

    def implicit(raw):
        return raw.replace(b"    require amount <= src.balance\n", b"")

    def drop_self_guard(image):
        # Turn balance < amount into balance < balance on the self branch.
        # Keep lengths, gas, addresses and the other branch unchanged.
        rt = image.runtime
        guard = bytes.fromhex("6024358110")
        assert rt.count(guard) == 1
        image.runtime = rt.replace(guard, bytes.fromhex("6024358010"))

    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for label, source in (("credit", credit), ("debit", debit)):
            assert trial(base / label, label, source).runtime == explicit.runtime
        no_guard = trial(base / "implicit", "Implicit solvency", implicit(credit))
        assert no_guard.runtime == compile_ast(parse(implicit(EXPLICIT))).runtime
        trial(base / "stale", "Omitted self-transfer solvency", implicit(credit),
              reject=True, fault=drop_self_guard)
        trial(base / "double", "Twice the scalar supply", minted.replace(
            b"to.balance += amount", b"to.balance = ?"))
        reserve = sample("Reservations")
        actual = trial(base / "reserve", "Two totals and a combined limit", reserve)
        assert actual.runtime == compile_ast(parse(reserve.replace(b"u.held = ?", b"u.held += amount"))).runtime
        trial(base / "fixed", "Fixed supply with event and error", sample("FixedUnits"))


if __name__ == "__main__":
    main()
