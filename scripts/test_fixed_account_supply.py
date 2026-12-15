"""Replay conservation from exact deployment and runtime bytes for local Fixed books."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_accounts as accounts
from test_fixed_account_updates import SHARES


def reject(model, files, expected):
    try:
        accounts.check(model, files, deploy=True, conserve=True)
    except SystemExit as exc:
        if "Certificate.lean:" not in str(exc) or expected not in str(exc):
            raise
        return
    raise AssertionError("Accepted a package without a valid conservation proof")


def run(folder):
    def compile_book(name, raw, total="total", balance="balance"):
        path = folder / f"{name}.lean"
        path.write_text(raw)
        model = accounts.source(path, total, balance, deploy=True)
        return model, accounts.infer(model)

    model, args = compile_book("Shares", SHARES)
    proven = accounts.emit(*args, deploy=True, conserve=True)
    plain = accounts.emit(*args, deploy=True)
    size = accounts.check(model, proven, deploy=True, conserve=True)
    assert size < len(bytes.fromhex(plain["runtime.hex"]))
    assert len(proven["creation.hex"]) < len(plain["creation.hex"])
    print(f"Verified supply on all direct histories of the {size}-byte book")

    # Archives retain their older (stronger) runtime proof and source
    # policy. Only the requested byte image may trigger this fallback.
    archive = accounts.emit(*args, deploy=True, conserve=True, match_code=bytes.fromhex(plain["runtime.hex"]))
    assert archive["runtime.hex"] == plain["runtime.hex"]
    assert "Accounts.Funded" not in archive["Certificate.lean"]
    assert accounts.check(model, archive, deploy=True, conserve=True)

    # Three selectors bypass the dispatch search. Check legacy replay
    # still selects the original image when the linker uses that fast path.
    short = SHARES.replace("  view totalSupply() : uint256 => s.total\n", "")
    _, small = compile_book("Shares", short)
    original = accounts.emit(*small, deploy=True)
    assert accounts.emit(*small, deploy=True, conserve=True, match_code=bytes.fromhex(
        original["runtime.hex"]))["runtime.hex"] == original["runtime.hex"]

    # Replay the real optimized image with the extra premise missing.
    stripped = proven["Certificate.lean"].replace(" (Accounts.Funded columns)", "")
    reject(model, proven | {"Certificate.lean": stripped}, "obligations")

    # Re-lift a well-formed image that also omitted the *necessary*
    # total overflow check. Even a conserved book must reject this.
    original = accounts.Updates.emit

    def unchecked(self, name, arm, emit, **kwargs):
        guard = f"{accounts.checked.GUARDS['ADD!']} {kwargs['reject']}"
        original(self, name, arm, lambda op: emit(op.replace(guard, "ADD")), **kwargs)

    with patch.object(accounts.Updates, "emit", unchecked):
        forged = accounts.emit(*args, deploy=True, conserve=True)
    assert len(forged["runtime.hex"]) < len(proven["runtime.hex"])
    reject(model, forged, "obligations")
    print("Replayed an archived image and rejected missing supply evidence and missing overflow checks")

    # Different ABI, fields and module. The macro works on the method list.
    renamed = (SHARES.replace("Shares", "Units").replace("balance", "held")
               .replace("total", "count").replace("joinPool", "allocate")
               .replace("leavePool", "redeem"))
    other, renamed_args = compile_book("Units", renamed, "count", "held")
    files = accounts.emit(*renamed_args, deploy=True, conserve=True)
    assert accounts.check(other, files, deploy=True, conserve=True)
    print("Verified the same property with renamed fields and methods")

    # The mutant is a faithful bytecode implementation of a *different*
    # model. Its burn increases supply. Reject the stronger request even
    # if the producer submits a valid certificate of runtime alone.
    bad, bad_args = compile_book("Shares", SHARES.replace("total -= n", "total += n"))
    basic = accounts.emit(*bad_args, deploy=True)
    checked = accounts.emit(*bad_args, deploy=True, conserve=True)
    # Only the matching join is eligible. The mismatched leave cannot
    # borrow a bound for a different operation.
    join, leave = bad_args[-1]
    assert accounts.Updates.resize(join) and not accounts.Updates.resize(leave)
    assert accounts.check(bad, basic, deploy=True)
    reject(bad, checked, "omega could not prove")
    reject(bad, basic, "Delivery")
    print("Rejected a mismatched supply delta and a certificate omitting the policy")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    if not parser.parse_args().prebuilt:
        accounts.fixed._lake("build", *accounts.MODULES)
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
