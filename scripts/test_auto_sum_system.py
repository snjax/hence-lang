"""Check simultaneous scalar and account updates against two arbitrary candidate states."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import verify_auto as checker
from test_affine import compile_ast
from test_auto import sample
from test_auto_unique import check
from test_property import rejected
from verify_auto import ROOT, WORK, run


TRANSFER = b"""contract Move {
  entity Holder(owner: address) { base: UInt extra: UInt }
  invariant sum(Holder.base) = 23
  invariant sum(Holder.extra) = 31
  constructor() { let h = Holder(msg.sender) h.base = 23 h.extra = 31 }
  external transfer(to: Holder, amount: UInt) {
    let from = Holder(msg.sender)
    from.base -= amount
    from.extra -= amount
    to.base = ?
    to.extra = ?
  }
}
"""

PLEDGE = b"""contract Pledge {
  entity Position(owner: address) { debt: UInt }
  state cash, owed: UInt
  invariant sum(Position.debt) = owed * 2
  invariant cash + owed == 1000
  constructor() { cash = 1000 }
  external borrow(n: UInt) {
    let p = Position(msg.sender)
    cash -= n
    owed = ?
    p.debt = ?
  }
  external repay(n: UInt) {
    let p = Position(msg.sender)
    p.debt -= n * 2
    cash = ?
    owed = ?
  }
}
"""


def sources():
    vault = (sample("ShareLedger")
             .replace(b"assets, issued:", b"assets, issued, buffer:")
             .replace(b"issued <= cap", b"issued + buffer == cap")
             .replace(b"issued = 5", b"issued = 5\n    buffer = cap - 5")
             .replace(b"member.units += n", b"member.units = ?\n    buffer = ?")
             .replace(b"issued -= n", b"issued -= n\n    buffer += n")
             .replace(b"issued -= cost", b"issued -= cost\n    buffer += cost"))
    market = (sample("LoanBook")
              .replace(b"p.owed += n", b"p.owed = ?")
              .replace(b"outstanding += n", b"outstanding = ?")
              .replace(b"outstanding -= n", b"outstanding = ?")
              .replace(b"cash += n", b"cash = ?"))
    assert vault.count(b"= ?") == 2 and market.count(b"= ?") == 4
    return dict(Move=TRANSFER, Pledge=PLEDGE, LoanBook=market, ShareLedger=vault,
                Explicit=TRANSFER.replace(b"= ?", b"+= amount"),
                Base=sample("LoanBook"),
                Loose=PLEDGE.replace(b"== 1000", b"<= 1000"),
                Owners=TRANSFER.replace(b"from.base -= amount", b"from.base = ?"))


def exercise(folder, linked, gas):
    variants = sources()
    files = {name: folder / (name + ".hence") for name in variants}
    for name, raw in variants.items():
        files[name].write_bytes(raw)
    run(ROOT, "build", "Hence.DSL.Property.Unique", "Hence.DSL.Source.Factory", "Hence.IR.Auto.Export")
    result = run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", *map(str, files.values()))
    parsed = dict(zip(files, map(json.loads, result.splitlines()), strict=True))
    positive = ("Move", "Pledge", "LoanBook", "ShareLedger")
    check(folder, [(files[k], parsed[k]) for k in positive])
    # Check a weakened constraint directly in Lean, bypassing synthesis.
    rejected(lambda: check(folder, [(files["Loose"], parsed["Loose"])]), "omega could not prove")
    for k in ("Loose", "Owners"):
        try:
            compile_ast(parsed[k])
        except ValueError as exc:
            if "no independent affine equation" not in str(exc):
                raise
        else:
            raise AssertionError(f"compiled underconstrained source {k}")
    try:
        check(folder, [(files["Owners"], parsed["Owners"])])
    except ValueError as exc:
        if "two unknown owners" not in str(exc):
            raise
    else:
        raise AssertionError("accepted two unknowns in the same conserved field")
    assert compile_ast(parsed["Move"]).runtime == compile_ast(parsed["Explicit"]).runtime
    market = compile_ast(parsed["LoanBook"])
    assert "outstanding" in market.derived
    assert len(market.runtime) <= len(compile_ast(parsed["Base"]).runtime)
    print("Proved four systems of sums and rejected two underconstrained specifications", flush=True)
    if linked:
        checker.dependencies(*checker.SUPPORT)
    if linked or gas:
        for k in positive:
            raw = files[k].read_bytes()
            package = folder / k
            package.mkdir()
            auto.prepare(package, raw, parsed[k])
            if linked:
                checker.audit(package, raw, parsed[k], create=True)
    if gas:
        from auto_tune import sandbox
        from test_auto_loan_book import transactions
        from test_auto_share_ledger import deploy_ledger, ledger
        with sandbox() as (rpc, _, _):
            _, owner, guest, transfer = deploy_ledger(rpc, folder / "Move", parsed["Move"])
            transfer("transfer", int(owner, 16), 23, expected=())
            transfer("transfer", int(owner, 16), 24)
            transfer("transfer", int(guest, 16), 23, expected=())
            _, _, _, credit = deploy_ledger(rpc, folder / "Pledge", parsed["Pledge"])
            credit("borrow", 9, expected=())
            credit("repay", 1 << 255)
            credit("repay", 10)
            credit("repay", 9, expected=())
            transactions(rpc, folder / "LoanBook", parsed["LoanBook"])
            ledger(rpc, folder / "ShareLedger", parsed["ShareLedger"], compile_ast(parsed["ShareLedger"]))
        print("Replayed the original borrowing and vault scenarios on Anvil", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--gas", action="store_true", help="run two-owner scenarios on pinned Anvil")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp), args.linked, args.gas)
