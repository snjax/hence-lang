"""Recheck all three new constructor combinations and layout failures in Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto_address_upgrade import ROOT, WORK, auto_upgrade, compile_source, verify

ORDINARY = b"""
contract Plain {
  state admin: address
  constructor() { admin = msg.sender }
  external view owner() = admin
}
"""
GUARDIAN = ORDINARY.replace(b"Plain", b"Guardian").replace(
    b"constructor() { admin = msg.sender }", b"constructor(selected: address) { admin = selected }")
BOTH = b"""
contract Extended {
  state balance: Nat
  state admin: address
  constructor(amount: Nat) { balance = amount }
  external view owner() = admin
  external view available() = balance
}
"""


def exercise(base):
    plain = compile_source(base/"plain", ORDINARY)
    user = compile_source(base/"user", GUARDIAN)
    assert plain.slots == user.slots == {"admin": 0}
    verify(base, "fixed_parameter", plain, user)
    verify(base, "parameter_fixed", user, plain)
    extended = compile_source(base/"extended", BOTH, user.slots)
    assert extended.slots == {"admin": 0, "balance": 1}
    verify(base, "parameter_parameter", user, extended)
    inferred = compile_source(base/"derived", b"""
contract Mirrored {
  state admin: address
  state used, copy: Nat
  invariant used <= 100
  invariant used == copy
  constructor(selected: address) { admin = selected }
  external distribute(value: Nat) {
    require value <= 100 - used
    used += value
    copy = ?
  }
}
""")
    assert set(inferred.slots) == {"admin", "used"}, inferred.slots
    verify(base, "derived_reset", inferred, inferred)
    moved = compile_source(base/"moved", BOTH)
    assert moved.slots == {"admin": 1, "balance": 0}
    verify(base, "moved_owner", user, moved, "omega could not prove")
    for label, candidate in (
            ("type_change", BOTH.replace(b"state admin: address", b"state admin: Nat")),
            ("renamed", BOTH.replace(b"admin", b"replacement"))):
        verify(base, label, user, compile_source(base/label, candidate), "false")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    auto_upgrade.checker.run(ROOT, "build", "FormalEVM.IR.Auto.Version")
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp))
