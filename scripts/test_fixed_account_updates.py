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
def init : Constructor State := boot [] (fun _ => Flow.done {})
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


def anvil(creation, runtime):
    sys.path.insert(0, str(accounts.verify.ROOT / "bench"))
    from run import chain, word, toolchain
    toolchain.activate()
    # Use exactly the budget of Package.progress with an empty access list.
    cost = f"""import FormalEVM.IR.Auto.Batch.AccountDeploy
open FormalEVM.IR.Auto.Batch
#eval Timed.required {list(creation)} {list(runtime)} Accounts.fresh [] ⟨0,0,0,0,0,[]⟩
"""
    required = int(accounts.fixed._lake("env", "lean", "--stdin", source=cost).splitlines()[-1])
    with chain.anvil() as rpc:
        alice, bob = rpc.call("eth_accounts")[:2]
        deploy = {"from": alice, "gas": hex(required), "data": "0x" + creation.hex()}
        for change in ({"gas": hex(required-1)}, {"value": "0x1"}, {"data": deploy["data"] + "00"}):
            rejected = rpc.send(deploy | change)
            assert rejected["status"] == "0x0" and not rejected["logs"]
            if rejected["contractAddress"]:
                assert rpc.call("eth_getCode", rejected["contractAddress"], "latest") == "0x"
        created = rpc.send(deploy)
        assert created["status"] == "0x1" and not created["logs"]
        assert int(created["gasUsed"], 16) == required
        at = created["contractAddress"]
        print(f"Anvil deployed {len(creation)} bytes at {at} with {required} gas")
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
        check(0, 0)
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
    model = accounts.source(path, deploy=True)
    args = accounts.infer(model)
    files = accounts.emit(*args, deploy=True)
    print(f"Verified {accounts.check(model, files, deploy=True)} bytes of mixed account code")
    if live:
        anvil(bytes.fromhex(files["creation.hex"]), bytes.fromhex(files["runtime.hex"]))

    def reject_deploy(candidate, artifacts, reason):
        try:
            accounts.check(candidate, artifacts, deploy=True)
        except SystemExit as exc:
            if "Certificate.lean:" not in str(exc) or reason not in str(exc):
                raise
            print(f"Rejected invalid deployment ({reason})")
        else:
            raise AssertionError("accepted invalid deployment")

    # Change the embedded runtime without changing the separate runtime file.
    forged = bytearray.fromhex(files["creation.hex"])
    forged[-1] ^= 1
    reject_deploy(model, files | {"creation.hex": forged.hex()}, "Timed.checked")
    path.write_text(SHARES.replace("Flow.done {}", "Flow.done { balance := fun _ => 1 }"))
    reject_deploy(accounts.source(path, deploy=True), files, "rfl")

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
