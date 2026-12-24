"""Derive conservation and non-dilution from account equations, without a runtime."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import property_proof as prop
import ratio_property as ratio
from test_auto_sum_system import sources
from test_property import rejected


TOY = b"""contract Bill {
  entity Holder(owner: address) { debt: UInt }
  state issued, reserve: UInt
  invariant sum(Holder.debt) = issued
  constructor() { reserve = 42 }
  external draw(n: UInt) {
    let h = Holder(msg.sender)
    reserve -= n
    h.debt += n * 3
    issued = ?
  }
}
"""

LOAN = ("--constant", "cash + outstanding")
VAULT = ("--nondecreasing-ratio", "assets", "issued")


def derive(folder, name, raw, flags):
    source, out = folder / f"{name}.hence", folder / f"{name}.lean"
    source.write_bytes(raw)
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "prove", source, *flags, "--out", out]
    subprocess.run(cmd, cwd=prop.ROOT, check=True)
    proof = out.read_text()
    assert f"def source : List Nat := {list(raw)}" in proof
    assert "import Hence.IR" not in proof and "import Hence.EVM" not in proof
    return proof


def exercise(folder):
    # No scalar conservation equation in either source. The aggregate change
    # must come from a single position and the frame over all other positions.
    derive(folder, "Bill", TOY, ("--constant", "reserve * 3 + issued"))
    examples = prop.ROOT / "examples/auto"
    market = ((examples / "LoanBook.hence").read_bytes()
              .replace(b"invariant cash + outstanding == liquidity", b"")
              .replace(b"outstanding += n", b"outstanding = ?")
              .replace(b"outstanding -= n", b"outstanding = ?"))
    assert b"cash + outstanding" not in market and market.count(b"outstanding = ?") == 2
    credit = derive(folder, "Credit", market, LOAN)
    assert credit.count(".update (b := b)") == 2

    vault = ((examples / "ShareLedger.hence").read_bytes()
             .replace(b"issued += n", b"issued = ?")
             .replace(b"issued -= n", b"issued = ?")
             .replace(b"issued -= cost", b"issued = ?"))
    assert vault.count(b"issued = ?") == 3
    price = derive(folder, "Price", vault, VAULT)
    assert price.count(".update (b := b)") == 3

    # The ABI stays fixed. Reject both a fresh attempt to prove the altered
    # economics and reuse of the good proof against these different literals.
    charge = market.replace(b"cash -= n", b"cash -= n + 1")
    bonus = vault.replace(b"member.units += n", b"member.units += n + 1")
    assert charge != market and bonus != vault
    failed = folder / "False.lean"
    query = LOAN[1].encode()
    rejected(lambda: prop.prove(charge, query, failed, order="constant"), "omega could not prove")
    rejected(lambda: ratio.prove(bonus, *VAULT[1:], failed), "omega could not prove")
    assert not failed.exists()
    abi = prop.parse(charge, query)["abi"]
    rejected(lambda: prop.certify(charge, query, abi, credit, order="constant"), "type mismatch")
    abi = prop.parse(bonus, b"assets")["abi"]
    rejected(lambda: ratio.certify(bonus, *VAULT[1:], abi, price), "type mismatch")

    # An unknown account or budget away from the requested ratio must still
    # have a checked Writes derivation, even if it cancels out of the property.
    coupled = sources()
    derive(folder, "Budget", coupled["ShareLedger"], VAULT)
    derive(folder, "Coupled", coupled["LoanBook"], LOAN)
    print("Checked account totals and rejected two changed rules and two stale certificates", flush=True)


if __name__ == "__main__":
    prop.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=prop.WORK) as tmp:
        exercise(Path(tmp))
