#!/usr/bin/env python3
"""An invariant `amount <= self.balance`, on bytecode: right contracts, and wrong variants of them.

Usage: tests/core/ether/test_ether.py [--show] [NAME...]

A right contract verifies, and its report names the invariant and the assumption about the sender of a transaction. A wrong
one is refused, only for this invariant and only in the named methods.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
import core
import core_explain
import core_solvers

UNSEEN = HERE.parent / "unseen"
BACKED = "sum(Holder.balance) <= self.balance"
LINE = "  external payable put() { held += paid }\n"
# The source as it was first written numbers its deals with a line that the reader refuses. See unseen/adapted.
NUMBERED = [("    count += 1\n", "    let before = count\n    count += 1\n"), ("Opened(count,", "Opened(before,"), ("return count\n", "return before\n")]
# The contract, what its ether covers, and replacements.
RIGHT = {
    "WrappedEther": (UNSEEN, "supply <= self.balance"),
    "DeadlineEscrow": (UNSEEN, "held <= self.balance", NUMBERED),
    "Backed": (HERE, BACKED),
    "Auction": (HERE, "refunds + (if settled then 0 else highest) <= self.balance"),
    "Splitter": (HERE, "dues + fees <= self.balance"),
    # pays ether into the contracts that it creates
    "Gifts": (HERE, "budget <= self.balance"),
    # others are inside while a payment is under way
    "Lender": (HERE, "held <= self.balance"),
    # pays ether and lets others in meanwhile
    "Payout": (HERE, "sum(Member.balance) <= self.balance"),
    # the same with a payment that calls no method, and with every method open
    "Teller": (HERE, "held <= self.balance"),
    # lends ether during a call and lets the borrower in to repay it
    "Flash": (HERE, "assets - lent <= self.balance"),
}
SEND = "    send(caller, amount)\n"
PAY = "    held -= amount\n    send(to, amount) during any\n"
TAKE = "    held -= amount\n    call client.got(amount) value amount during (put, owed)\n"
# The contract, the replacements, and the methods that have to be named.
WRONG = {
    "PaysTwice": ("WrappedEther", [(SEND, 2 * SEND)], {"withdraw(uint256)"}),
    "PaysMore": ("Backed", [("send(caller, amount)", "send(caller, amount + 1)")], {"withdraw(uint256)"}),
    "PaysAnybody": ("Backed", [("  external withdraw", "  external drain(n: UInt) { send(caller, n) }\n\n  external withdraw")], {"drain(uint256)"}),
    "MintsFree": ("Backed", [("  external withdraw", "  external gift(to: Holder) { to.balance += 1 }\n\n  external withdraw")], {"gift(address)"}),
    "MovesMore": ("Backed", [("to.balance += amount", "to.balance += amount + 1")], {"transfer(address,uint256)"}),
    "BookedTwice": ("DeadlineEscrow", [("held += paid", "held += 2 * paid")], {"open(address,uint256)"}),
    "SettlesAgain": ("Auction", [("    settled = true\n", "")], {"settle()"}),
    "KeepsRefund": ("Auction", [("    me.refund = 0\n    refunds -= amount\n", "")], {"withdraw()"}),
    "ForgetsFee": ("Splitter", [("half = (paid - fee) / 2", "half = paid / 2"), ("paid - fee - half", "paid - half")], {"receive()"}),
    "GivesUnbooked": ("Gifts", [("    budget -= amount\n", "    require amount <= budget\n")], {"give(address,uint256)"}),
    "LendsUnbooked": ("Flash", [("    lent = amount\n", "")], {"borrow(address,uint256)"}),
    # The rest that the client pays too much is booked twice.
    "RepaidTwice": ("Flash", [("paid - lent", "paid")], {"repay()"}),
    # Nobody has to send ether to a constructor.
    "StartsPoor": ("Lender", [(LINE, "  constructor() { held = 5 }\n" + LINE)], {"constructor"}),
    # core-audit: in a constructor the balance has the payment in it already.
    "CountsPaidTwice": ("Lender", [(LINE, "  constructor() payable { held = self.balance + paid }\n" + LINE)], {"constructor"}),
    # core-audit: what is left after a closed call is not the balance before it.
    "SpendsSurplusTwice": ("Lender", [(TAKE, "    require amount <= self.balance - held\n    call client.got(amount) value amount\n    send(caller, amount)\n")], {"take(address,uint256)"}),
    # The contract can be the receiver of its own payment, and then `paid` is no new ether.
    "PaysItself": ("Lender", [(LINE, "  external give(to: address, n: UInt) { send(to, n) }\n" + LINE)], {"give(address,uint256)"}),
    # The others see the total before the payment has been booked.
    "BooksLate": ("Lender", [(TAKE, "    require amount <= held\n    call client.got(amount) value amount during (put, owed)\n    held -= amount\n")], {"take(address,uint256)"}),
    # The receiver comes back before his share is smaller.
    "PaysFirst": ("Payout", [("    Member(caller).balance -= amount\n    send(caller, amount) during any\n",
                              "    require amount <= Member(caller).balance\n    send(caller, amount) during any\n    Member(caller).balance -= amount\n")],
                  {"take(uint256)"}),
    # What was no debt before the call can be gone after it.
    "SurplusLate": ("Lender", [(TAKE, "    let more = self.balance - held\n    call client.got(amount) during (put, owed)\n    send(caller, more)\n")], {"take(address,uint256)"}),
    "PaysAgain": ("Lender", [(TAKE, TAKE + "    call client.got(amount) value amount during (put, owed)\n")], {"take(address,uint256)"}),
    # The same two with a payment that calls no method.
    "PaysLate": ("Teller", [(PAY, "    require amount <= held\n    send(to, amount) during any\n    held -= amount\n")], {"take(address,uint256)"}),
    "PaysOnceMore": ("Teller", [(PAY, PAY + "    send(to, amount) during any\n")], {"take(address,uint256)"}),
}


def source(name):
    contract, changes = (name, []) if name in RIGHT else WRONG[name][:2]
    folder, _, *more = RIGHT[contract]
    text = (folder / f"{contract}.hence").read_text()
    for old, new in [*sum(more, []), *changes]:
        assert text.count(old) == 1, (name, old)
        text = text.replace(old, new)
    return contract, text


def main():
    show = "--show" in sys.argv
    names = [x for x in sys.argv[1:] if x != "--show"] or [*RIGHT, *WRONG]
    core_solvers.find()
    core.built("test_ether", *core.MODULES)
    core.tactics("compiled", "test_ether")
    bad = 0
    with TemporaryDirectory(prefix="hence-ether-") as tmp:
        for name in names:
            contract, text = source(name)
            covered = RIGHT[contract][1]
            path, start = Path(tmp) / f"{name}.hence", time.monotonic()
            path.write_text(text)
            try:
                report = core.build(path, Path(tmp) / name, core.BLOCK)
                [row] = report["ether"]
                said, seen = "verified", (row["contract"], row["condition"], f"no transaction is sent by an account that holds the code of a {contract}." in report["deployment"][-1]["condition"])
                fine = name in RIGHT and seen == (contract, covered, True)
                shown = core_explain.report(report, name)
            except core.Rejected as exc:
                rows = exc.open
                said, seen = f"refused, {exc.reason}", {r["method"] for r in rows}
                fine = name in WRONG and seen == WRONG[name][2] and all(r.get("owes", {}).get("condition") == covered for r in rows)
                shown = core_explain.rejection(exc)
            bad += not fine
            print(f"{'ok ' if fine else 'BAD'} {name}: {said} {seen}, {time.monotonic()-start:.0f} s", flush=True)
            if show or not fine:
                print("\n".join("    " + x for x in shown))
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
