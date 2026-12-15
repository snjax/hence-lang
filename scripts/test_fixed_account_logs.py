"""Replay indexed events together with account conservation and self-transfers."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import account_package
import fixed_accounts as accounts
from test_fixed_account_supply import reject
from test_fixed_account_transfers import anvil


def run(folder, prebuilt, live):
    if not prebuilt:
        accounts.fixed._lake("build", *accounts.MODULES)
    text = (accounts.verify.ROOT / "examples/fixed/Shares.lean").read_text()
    source = (text.replace("  view totalSupply", "  event Transfer(indexed address, indexed address, uint256)\n  view totalSupply")
              .replace("total += n }", "total += n } emit Transfer(0, msg.sender, n)")
              .replace("total -= n }", "total -= n } emit Transfer(msg.sender, 0, n)")
              .replace("balance[dst] += n }", "balance[dst] += n } emit Transfer(msg.sender, dst, n)"))
    path = folder / "Shares.lean"
    path.write_text(source)
    model = account_package.model(path)
    args = accounts.infer(model)
    files = accounts.emit(*args, deploy=True, conserve=True)
    size = accounts.check(model, files, deploy=True, conserve=True, condition=True)
    abi = json.loads(files["abi.json"])
    assert abi[-1]["type"] == "event" and abi[-1]["name"] == "Transfer"
    assert [(r["indexed"], r["type"]) for r in abi[-1]["inputs"]] == [
        (True, "address"), (True, "address"), (False, "uint256")]
    assert files["runtime.hex"].count(f'{args[-1][0]["logs"][0]["tag"]:064x}') == 1
    print(f"Verified {size} bytes with a shared Transfer topic and a conserved supply")
    if live:
        anvil(files, "Transfer")

    # Re-lift the actual altered bytecode. Valid trace and dispatch
    # certificates alone cannot establish the source journal.
    for kind in ("signature", "recipient", "amount"):
        altered = deepcopy(args)
        log = altered[-1][-1]["logs"][0]
        if kind == "signature":
            log["tag"] ^= 1
        elif kind == "recipient":
            log["args"][1][1] = ["caller", 0]
        else:
            log["args"][2][1] = ["arg", 0]
        forged = accounts.emit(*altered, deploy=True, conserve=True)
        assert forged["runtime.hex"] != files["runtime.hex"]
        reject(model, forged, "obligations")
        print("Rejected forged event", kind)

    path = folder / "Book.lean"
    path.write_text(source.replace("Shares", "Book").replace("Transfer", "Moved")
                    .replace("send(", "pay(").replace("balance", "held").replace("total", "count"))
    other = account_package.model(path)
    renamed = accounts.infer(other)
    for conserve in (True, False):
        files = accounts.emit(*renamed, deploy=True, conserve=conserve, expected_calls=100)
        assert accounts.check(other, files, deploy=True, conserve=conserve, condition=conserve)
    print("Replayed renamed fields, method and event with and without the supply bound")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.prebuilt, args.anvil)
