"""Replay constructor arguments alongside zero-initialized address fields."""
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


def main():
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        for name, raw, inputs, slots in (
            ("Budget", SINGLE, ["uint256"], {"budget": 0}),
            ("Fund", BATCH, ["address", "uint256"], {"admin": 0, "funds": 1}),
        ):
            source = base / f"{name}.fem"
            source.write_bytes(raw)
            package = auto.build(source, base / name)
            check.verify(source, package)
            ctor = json.loads((package / "abi.json").read_bytes())[0]
            assert ctor["type"] == "constructor" and [x["type"] for x in ctor["inputs"]] == inputs
            assert json.loads((package / "plan.json").read_bytes())["slots"] == slots
        # Keep the runtime intact. Reconstruct both proofs from modified
        # installers to ensure the constructor obligation still rejects them.
        trial(base / "slot", "Wrong scalar destination", SINGLE, reject=True, reason="false",
              creation_fault=change(23, 0, 1))
        trial(base / "width", "Wrong address width", BATCH, reject=True, reason="false",
              creation_fault=change(29, 160, 161))


if __name__ == "__main__":
    main()
