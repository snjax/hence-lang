"""Replay parameterized deployments with initialized and untouched entity fields."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import verify_auto as check
from test_auto import trial
from test_auto_parameter import change


SINGLE = b"""contract Budget {
  entity Wallet(owner: address) { points: Nat }
  state budget: Nat
  constructor(amount: Nat) { budget = amount }
  external view left() = budget
  external view pointsOf(user: Wallet) = user.points
}
"""

BATCH = b"""contract Fund {
  entity Wallet(owner: address) {
    points: Nat
    locked: Nat
  }
  state admin: address
  state funds: Nat
  constructor(who: address, amount: Nat) {
    admin = who
    funds = amount
  }
  external view pointsOf(user: Wallet) = user.points
  external view lockedOf(user: Wallet) = user.locked
}
"""

ISSUE = b"""contract Issuer {
  entity Wallet(owner: address) { balance: Nat }
  state supply: Nat
  invariant sum(Wallet.balance) = supply
  constructor(initial: Nat) {
    let user = Wallet(msg.sender)
    user.balance = initial
    supply = initial
  }
  external view balanceOf(wallet: Wallet) = wallet.balance
  external view totalSupply() = supply
}
"""

MIXED = b"""contract Funded {
  entity Wallet(owner: address) {
    points: Nat
    extra: Nat
    locked: Nat
  }
  state admin: address
  state funds: Nat
  constructor(amount: Nat, who: address) {
    let user = Wallet(msg.sender)
    admin = who
    user.locked = 47
    funds = amount
    user.points = amount
  }
  external view pointsOf(user: Wallet) = user.points
  external view lockedOf(user: Wallet) = user.locked
}
"""


def main():
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        for name, raw, inputs, slots in (
            ("Budget", SINGLE, ["uint256"], {"budget": 0}),
            ("Fund", BATCH, ["address", "uint256"], {"admin": 0, "funds": 1}),
            ("Issuer", ISSUE, ["uint256"], {"supply": 0}),
            ("Funded", MIXED, ["uint256", "address"], {"admin": 0, "funds": 1}),
        ):
            source = base / f"{name}.fem"
            source.write_bytes(raw)
            package = auto.build(source, base / name)
            check.verify(source, package)
            ctor = json.loads((package / "abi.json").read_bytes())[0]
            assert ctor["type"] == "constructor" and [x["type"] for x in ctor["inputs"]] == inputs
            assert json.loads((package / "plan.json").read_bytes())["slots"] == slots
        two = (check.ROOT / "examples/auto/Reservations.fem").read_bytes()
        dynamic = (two.replace(b"constructor()", b"constructor(initial: Nat)")
                   .replace(b" = 100", b" = initial")
                   .replace(b"reserved + available == 100", b"reserved + available <= 2^256 - 1"))
        trial(base / "two", "Two initial totals from an argument and default zero", dynamic)
        trial(base / "inconsistent", "Initial total differs from balance",
              ISSUE.replace(b"supply = initial", b"supply = 11"), reject=True)
        # Keep the runtime intact. Reconstruct both proofs from modified
        # installers to ensure the constructor obligation still rejects them.
        trial(base / "slot", "Wrong scalar destination", SINGLE, reject=True, reason="false",
              creation_fault=change(23, 0, 1))
        trial(base / "width", "Wrong address width", BATCH, reject=True, reason="false",
              creation_fault=change(29, 160, 161))
        trial(base / "field", "Wrong constructor field", ISSUE, reject=True, reason="false",
              creation_fault=change(29, 1, 2))
        trial(base / "owner", "Wrong constructor owner", ISSUE, reject=True, reason="false",
              creation_fault=change(33, 0x33, 0x30))


if __name__ == "__main__":
    main()
