"""Per-entity constraints, storage reads after writes and collateral boundaries."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_tune import sandbox
from test_affine import compile_ast
from test_auto import WORK, auto, checked_image, parse, sample, trial
from test_auto_share_ledger import deploy_ledger
from test_property import rejected
from verify_auto import audit

SEEDED = b"""contract Credit {
  entity Position(owner: address) { locked: UInt owed: UInt }
  invariant each p: Position, p.owed * 3 <= p.locked * 2
  constructor() { let p = Position(msg.sender) p.locked = 5 p.owed = 3 }
  external repay(n: UInt) {
    let p = Position(msg.sender)
    p.owed -= n
  }
}"""

TERMS = b"""contract Terms {
  entity Client(owner: address) { limit: UInt debt: UInt }
  invariant each a: Client, a.limit <= 1000
  invariant each p: Client, p.debt * 5 <= p.limit * 4
  external repayFor(who: Client, n: UInt) { who.debt -= n }
}"""

MARGIN = b"""contract Pledge {
  entity Position(owner: address) { locked: UInt owed: UInt }
  state total: UInt
  invariant sum(Position.locked) = total
  invariant each p: Position, p.locked <= 1000
  invariant each p: Position, p.owed * 3 <= p.locked * 2
  constructor() { let p = Position(msg.sender) p.locked = 10 total = 10 p.owed = 5 }
  external release(n: UInt) {
    let p = Position(msg.sender)
    require p.owed * 3 <= (p.locked - n) * 2
    p.locked -= n
    total -= n
  }
}"""

TRANSFER = b"""contract Transfer {
  entity Wallet(owner: address) { units: UInt }
  invariant sum(Wallet.units) = 1000
  invariant each u: Wallet, u.units <= 1000
  constructor() { let me = Wallet(msg.sender) me.units = 1000 }
  external transfer(to: Wallet, amount: UInt) {
    let src = Wallet(msg.sender)
    src.units -= amount
    to.units = ?
  }
}"""


def wrong_read(image):
    # Between SSTORE and SLOAD, replace PUSH0 (portfolio total) with
    # DUP2 (the key just written). The SLOAD then sees the new collateral.
    original = bytes.fromhex("555f54035f55")
    assert image.runtime.count(original) == 1
    image.runtime = image.runtime.replace(original, bytes.fromhex("558154035f55"))


def controls(base):
    trial(base / "terms", "Two address predicates", TERMS)
    trial(base / "transfer", "Aliasing wallet owners", TRANSFER)
    # The only bounds justifying both one-word multiplications are individual.
    trial(base / "margin", "Per-position arithmetic bounds", MARGIN)
    trial(base / "alias", "Wrong post-write read", MARGIN, fault=wrong_read, reject=True)
    trial(base / "seed", "Solvent at deployment", SEEDED)
    trial(base / "bad-seed", "Insolvent at deployment",
          SEEDED.replace(b"p.owed = 3", b"p.owed = 4"), reject=True)
    # The altered transition is executable. Starting at (5,3), repay(1)
    # now leaves (4,3). Only the quantified invariant rules this out.
    wrong = SEEDED.replace(b"p.owed -= n", b"p.locked -= n")
    trial(base / "unsafe", "Debt left uncovered", wrong, reject=True)
    loose = b"\n".join(line for line in wrong.splitlines() if b"invariant each" not in line)
    trial(base / "loose", "Same transition without the predicate", loose)


def transactions(rpc, folder, data):
    _, sender, guest, call = deploy_ledger(rpc, folder, data)

    def check(a, b):
        for user, (collateral, debt) in ((sender, a), (guest, b)):
            call("collateralOf", int(user, 16), expected=collateral)
            call("debtOf", int(user, 16), expected=debt)
        call("available", expected=1000 - a[1] - b[1])

    check((0, 0), (0, 0))
    call("pledge", 5, expected=())
    call("draw", 4)
    call("draw", 3, expected=(), suffix="cafe")
    call("release", 1)
    call("repay", 4)
    call("draw", 1, caller=guest)
    check((5, 3), (0, 0))
    call("pledge", 2996, caller=guest)
    call("pledge", 2995, caller=guest, expected=())
    call("draw", 998, caller=guest)  # Enough collateral but insufficient cash.
    call("draw", 997, caller=guest, expected=())
    check((5, 3), (2995, 997))
    call("release", 1)  # Aggregate solvency would allow this, individual solvency forbids it.
    check((5, 3), (2995, 997))
    call("repay", 1, expected=())
    call("release", 2, expected=())
    call("draw", 1, caller=guest, expected=())
    check((3, 2), (2995, 998))


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    raw = sample("LoanBook")
    for change in (b"each cash: Position, cash.owed", b"each p: Unknown, p.owed",
                   b"each p: Position, p.missing", b"each p: Position, Position(msg.sender).owed"):
        invalid = raw.replace(b"each p: Position, p.owed", change)
        rejected(lambda: parse(invalid), "invalid dsl")
    loose = b"\n".join(line for line in raw.splitlines() if b"invariant each" not in line)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        folder = base / "ledger"
        folder.mkdir()
        data = parse(raw)
        auto.prepare(folder, raw, data)
        image = checked_image(folder, data)
        assert len(data["selectors"]) == 7
        assert image.runtime == compile_ast(parse(loose)).runtime
        print("LoanBook", len(image.runtime), "runtime bytes with or without the invariant", flush=True)
        if gas:
            with sandbox() as (rpc, _, _):
                transactions(rpc, folder, data)
        if linked:
            controls(base)
            audit(folder, raw, data, create=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="verify deployment, transitions and negative controls")
    parser.add_argument("--gas", action="store_true", help="exercise actual transactions on pinned Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
