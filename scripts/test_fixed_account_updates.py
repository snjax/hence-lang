"""End-to-end tests of symbolic balances in local Fixed actions."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_accounts as accounts
from test_fixed_accounts import rejects

SHARES = """import FormalEVM.DSL.Fixed.Syntax
open FormalEVM DSL.Fixed
namespace Shares
structure State where
  balance : Nat → Nat := fun _ => 0
  total : Nat := 0
def methods : List (Endpoint State) := api (s, msg) {
  view balanceOf(owner : address) : uint256 => s.balance owner
  external joinPool(n : uint256) => do
    let b ← DSL.Checked.add (s.balance msg.sender) n
    update s { total += n, balance = fun k => if k = msg.sender then b else s.balance k }
  view totalSupply() : uint256 => s.total
  external leavePool(n : uint256) => do
    let b ← DSL.Checked.sub (s.balance msg.sender) n
    update s { total -= n, balance = fun k => if k = msg.sender then b else s.balance k }
}
end Shares
"""


def anvil(runtime):
    sys.path.insert(0, str(accounts.verify.ROOT / "bench"))
    from run import chain, word, toolchain
    toolchain.activate()
    with chain.anvil() as rpc:
        alice, bob = rpc.call("eth_accounts")[:2]
        at = "0x" + "00" * 18 + "0301"
        rpc.call("anvil_setCode", at, "0x" + runtime.hex())
        assert rpc.call("eth_getCode", at, "latest") == "0x" + runtime.hex()
        enter, exit_ = (rpc.keccak(name)[:10] for name in (b"joinPool(uint256)", b"leavePool(uint256)"))

        def step(caller, sig, n, ok=True):
            receipt = rpc.send({"to": at, "from": caller, "gas": hex(200000), "data": sig + word(n).hex()})
            assert receipt["status"] == hex(int(ok))
            assert not receipt["logs"]

        def check(a, b):
            for owner, balance in [(alice, a), (bob, b)]:
                data = "0x70a08231" + word(int(owner, 16)).hex()
                assert rpc.query({"to": at, "data": data}) == (True, "0x" + word(balance).hex())
            assert rpc.query({"to": at, "data": "0x18160ddd"}) == (True, "0x" + word(a + b).hex())

        maximum = (1 << 256) - 1
        step(alice, enter, 17)
        step(bob, enter, maximum - 17)
        check(17, maximum - 17)
        step(alice, enter, 1, False)  # balance fits but total would overflow
        step(alice, exit_, 18, False)  # total fits but caller has insufficient shares
        check(17, maximum - 17)
        step(alice, exit_, 5)
        step(bob, enter, 4)
        check(12, maximum - 13)
        print("Anvil checked both balance updates and both rejection paths")


def run(folder, prebuilt, live):
    if not prebuilt:
        accounts.fixed._lake("build", *accounts.MODULES)
    path = folder / "Shares.lean"
    path.write_text(SHARES)
    model = accounts.source(path)
    args = accounts.infer(model)
    files = accounts.emit(*args)
    print(f"Verified {accounts.check(model, files)} bytes of mixed account code")
    if live:
        anvil(bytes.fromhex(files["runtime.hex"]))

    # Regenerate all paths on the wrong layout, so byte checks alone succeed.
    with patch.object(accounts.Updates, "keys", ("1", "CALLER 3 ADD")):
        wrong = accounts.emit(*args)
    rejects(model, wrong, "obligations")

    # Projection onto msg.sender alone cannot detect destroying everyone else's balance.
    path.write_text(SHARES.replace("else s.balance k", "else 0", 1))
    reset = accounts.source(path)
    altered = accounts.emit(*accounts.infer(reset))
    assert altered["runtime.hex"] == files["runtime.hex"]
    rejects(reset, altered, "obligations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.prebuilt, args.anvil)
