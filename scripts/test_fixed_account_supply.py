"""Replay conservation from exact deployment and runtime bytes for local Fixed books."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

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
    size = accounts.check(model, proven, deploy=True, conserve=True)
    print(f"Verified supply on all direct histories of the {size}-byte book")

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
    assert basic["runtime.hex"] == checked["runtime.hex"]
    assert basic["creation.hex"] == checked["creation.hex"]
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
