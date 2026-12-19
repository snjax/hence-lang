"""Replay parameterized deployments with initialized and untouched entity fields."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import auto_batch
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

MIXED = (check.ROOT / "examples/auto/Funded.hence").read_bytes()


def reordered(base):
    """A reordered entity with two constructor writers has identical bytes."""
    first = base / "Funded"
    source = base / "Reordered.hence"
    source.write_bytes(MIXED.replace(b"points: Nat", b"held: Nat").replace(
        b"locked: Nat", b"points: Nat").replace(b"held: Nat", b"locked: Nat"))
    second = auto.build(source, base / "Reordered", pinned=auto.previous(first))
    check.verify(source, second)
    for name in ("creation.hex", "runtime.hex"):
        assert (first / name).read_bytes() == (second / name).read_bytes()
    assert auto.previous(second).banks == ("points", "extra", "locked")


def distinct_owners(base):
    raw = (check.ROOT / "examples/auto/Grant.hence").read_bytes()
    trial(base / "grant", "Two grants sharing a field", raw)
    creator = raw.replace(b"first: address, ", b"").replace(b"first", b"msg.sender")
    trial(base / "creator", "Grant to creator and ABI recipient", creator)
    reverse = creator.replace(b"let a =", b"require second != msg.sender\n    let a =")
    assert auto_batch.distinct(check.parse(reverse)) == [(None, 0)]
    trial(base / "wrongEnv", "ADDRESS in place of CALLER in the comparison", creator,
          reject=True, reason="false", creation_fault=change(34, 0x33, 0x30))
    # Change parameter positions, order of checks and field updates. This
    # introduces a third owner and a total depending on an arbitrary word.
    three = (raw.replace(b"invariant sum(Wallet.points) = 100",
                         b"state total: Nat\n  invariant sum(Wallet.points) = total + 47")
             .replace(b"second: address", b"amount: Nat, second: address, third: address")
             .replace(b"require first != second", b"require second != first\n"
                      b"    require third != second\n    require first != third")
             .replace(b"a.points = 40", b"let c = Wallet(third)\n    c.points = 7\n"
                      b"    a.points = amount\n    total = amount")
             .replace(b"b.points = 60", b"b.points = 40"))
    trial(base / "three", "Three grants with symbolically checked total", three)
    for invalid in (raw.replace(b"require first != second", b""),
                    three.replace(b"require first != third", b"")):
        try:
            list(auto_batch.assignments(check.parse(invalid)))
        except ValueError as err:
            assert "alias" in str(err)
        else:
            raise AssertionError("accepted a missing pairwise guard")
    # Keep the method bytes and storage destinations, change EQ to XOR.
    trial(base / "compare", "Reversed constructor branch", raw, reject=True, reason="false",
          creation_fault=change(52, 0x14, 0x18))


def shared_owners(base):
    raw = (check.ROOT / "examples/auto/SharedGrant.hence").read_bytes()
    # Lean checks both address cases, the unread owners and the global sum.
    trial(base / "credits", "Credits with possibly overlapping addresses", raw)
    creator = raw.replace(b"first: address, ", b"").replace(b"first", b"msg.sender")
    trial(base / "creatorCredits", "Credit to creator and an assignment",
          creator.replace(b"b.points += 60", b"b.points = 60"))
    maximum = 2**256 - 1
    wide = raw.replace(b"= 100", f"= {maximum}".encode()).replace(b"+= 60", f"+= {maximum-40}".encode())
    trial(base / "lastWord", "Largest representable overlapping sum", wide)
    trial(base / "wrongCredit", "Incorrect equality for accumulating grants", raw,
          reject=True, reason="false", creation_fault=change(67, 0x14, 0x18))
    for invalid in (raw.replace(b"+= 40", f"+= {2**256-1}".encode()),
                    raw.replace(b"second: address", b"second: address, amount: Nat")
                       .replace(b"+= 40", b"+= amount")):
        try:
            list(auto_batch.assignments(check.parse(invalid)))
        except ValueError as err:
            assert "exceed" in str(err)
        else:
            raise AssertionError("accepted a possible wraparound when owners coincide")


def guarded_credits(base):
    # A single key can receive either of the first two amounts, never both.
    # The total is wider than a word but every account fits, even on equality.
    maximum = 2**256 - 1
    raw = (check.ROOT / "examples/auto/SharedGrant.hence").read_bytes()
    guarded = (raw.replace(b"= 100", f"= {maximum+12}".encode())
               .replace(b"second: address", b"second: address, third: address")
               .replace(b"let a =", b"require first != second\n    let a =")
               .replace(b"b.points += 60", b"b.points += 12\n    let c = Wallet(third)\n" +
                        f"    c.points += {maximum-40}".encode()))
    trial(base / "guarded", "Overlapping credits with mutually exclusive earlier owners", guarded)
    # Changing just the guard in creation must invalidate the certificate.
    trial(base / "guardFlip", "Mutated credit separation guard", guarded,
          reject=True, reason="false", creation_fault=change(62, 0x14, 0x18))
    for invalid in (guarded.replace(b"require first != second", b""),
                    guarded.replace(b"+= 40", b"+= 41")):
        try:
            list(auto_batch.assignments(check.parse(invalid)))
        except ValueError as err:
            assert "exceed" in str(err)
        else:
            raise AssertionError("accepted an overflowing subset of credits")


def main():
    # An argument may coincide with msg.sender. A second assignment to
    # the same field cannot then describe a valid transition.
    conflict = MIXED.replace(b"user.points = amount", b"user.locked = amount")
    try:
        list(auto_batch.assignments(check.parse(conflict)))
    except ValueError as err:
        assert "alias" in str(err)
    else:
        raise AssertionError("accepted two assignments with aliased owners")
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        for name, raw, inputs, slots in (
            ("Budget", SINGLE, ["uint256"], {"budget": 0}),
            ("Fund", BATCH, ["address", "uint256"], {"admin": 0, "funds": 1}),
            ("Issuer", ISSUE, ["uint256"], {"supply": 0}),
            ("Funded", MIXED, ["uint256", "address"], {"admin": 0, "funds": 1}),
        ):
            source = base / f"{name}.hence"
            source.write_bytes(raw)
            package = auto.build(source, base / name)
            check.verify(source, package)
            ctor = json.loads((package / "abi.json").read_bytes())[0]
            assert ctor["type"] == "constructor" and [x["type"] for x in ctor["inputs"]] == inputs
            assert json.loads((package / "plan.json").read_bytes())["slots"] == slots
        reordered(base)
        distinct_owners(base)
        shared_owners(base)
        guarded_credits(base)
        two = (check.ROOT / "examples/auto/Reservations.hence").read_bytes()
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
        trial(base / "source", "Wrong constructor owner argument", MIXED, reject=True, reason="false",
              creation_fault=change(43, 116, 84))


if __name__ == "__main__":
    main()
