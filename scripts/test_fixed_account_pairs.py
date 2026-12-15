"""Verify pair assignments and delegated transfers on a conserved account ledger."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import account_package
import fixed_accounts as accounts
from test_fixed_account_supply import reject


def anvil(files, *, unlimited):
    sys.path.insert(0, str(accounts.verify.ROOT / "bench"))
    from run import chain, word, toolchain
    toolchain.activate()
    with chain.anvil() as rpc:
        alice, bob, carol = rpc.call("eth_accounts")[:3]
        a, b, c = (int(owner, 16) for owner in (alice, bob, carol))
        rc = rpc.send({"from": alice, "gas": hex(500000), "data": "0x" + files["creation.hex"].strip()})
        assert rc["status"] == "0x1"
        at = rc["contractAddress"]
        assert rpc.call("eth_getCode", at, "latest") == "0x" + files["runtime.hex"].strip()
        topic = rpc.keccak(b"Approval(address,address,uint256)")
        transfer = rpc.keccak(b"Transfer(address,address,uint256)")
        spend = b"transferFrom(address,address,uint256)"
        maximum = (1 << 256) - 1
        expected = {(a, b): 0, (a, a): 0, (b, a): 0, (a, c): 0}

        def query(owner, spender, *, ok=True):
            data = rpc.keccak(b"allowance(address,address)")[:10] + (word(owner) + word(spender)).hex()
            tx = {"from": carol, "to": at, "gas": hex(200000), "data": data}
            assert rpc.query(tx) == (ok, "0x" + (word(expected[owner, spender]).hex() if ok else ""))

        def check_table():
            for (owner, spender), n in expected.items():
                query(owner, spender)
                slot = (1 << 161) | int(rpc.keccak(word(owner) + word(spender)), 16)
                assert int(rpc.call("eth_getStorageAt", at, hex(slot), "latest"), 16) == n

        def call(sender, signature, *args, ok=True):
            data = rpc.keccak(signature)[:10] + b"".join(map(word, args)).hex()
            tx = {"from": sender, "to": at, "gas": hex(200000), "data": data}
            result = word(1).hex() if ok and len(args) in (2, 3) else ""
            assert rpc.query(tx) == (ok, "0x" + result)
            receipt = rpc.send(tx)
            assert receipt["status"] == hex(int(ok))
            if ok and signature == approve:
                owner = int(sender, 16)
                spender, n = args
                expected[owner, spender] = n
                log, = receipt["logs"]
                assert log["address"] == at
                assert log["topics"] == [topic, "0x" + word(owner).hex(), "0x" + word(spender).hex()]
                assert log["data"] == "0x" + word(n).hex()
            elif ok and signature == spend:
                owner, dst, n = args
                pair = (owner, int(sender, 16))
                if not unlimited or expected[pair] != maximum:
                    expected[pair] -= n
                log, = receipt["logs"]
                assert log["topics"] == [transfer, "0x" + word(owner).hex(), "0x" + word(dst).hex()]
                assert log["data"] == "0x" + word(n).hex()
            else:
                assert not receipt["logs"]
            check_table()

        approve = b"approve(address,uint256)"
        check_table()
        query(1 << 160, b, ok=False)
        query(a, 1 << 160, ok=False)
        call(alice, approve, b, maximum)
        call(bob, approve, a, 7)
        call(alice, approve, a, 17)
        call(alice, b"joinPool(uint256)", maximum)
        call(bob, spend, a, a, maximum)
        call(bob, spend, a, a, 1, ok=unlimited)
        call(alice, b"leavePool(uint256)", maximum - 42)
        call(alice, approve, b, maximum)
        call(bob, spend, a, b, 43, ok=False)
        call(bob, spend, a, c, 1)
        call(alice, approve, b, maximum - 1)
        call(bob, spend, a, a, 5)
        assert expected[a, b] == maximum - 6
        call(alice, b"send(address,uint256)", b, 13)
        call(alice, approve, c, 19)
        call(alice, approve, b | (1 << 160), 9, ok=False)
        call(alice, approve, b, ok=False)
        call(alice, approve, b, 0)
        call(bob, spend, a, b, 1, ok=False)
        call(bob, spend, a, a, 0)
        call(alice, approve, b, 39)
        call(bob, spend, a, c, 30, ok=False)  # failed balance must restore allowance
        call(bob, spend, a, a, 21)
        call(bob, spend, a, b, 19, ok=False)  # self-transfer still spent 21
        call(bob, spend, a | (1 << 160), b, 3, ok=False)
        call(bob, spend, a, b | (1 << 160), 3, ok=False)
        call(bob, spend, a, b, ok=False)
        call(bob, spend, a, b, 18)
        call(carol, spend, a, c, 6)
        call(alice, spend, a, b, 4)
        assert int(rpc.call("eth_getStorageAt", at, "0x1", "latest"), 16) == 42
        for owner, n in ((a, 0), (b, 35), (c, 7)):
            assert int(rpc.call("eth_getStorageAt", at, hex(owner + 2), "latest"), 16) == n
        print("Anvil checked pair order, self, max, reset, reverts and delegated transfers")


def run(folder, prebuilt, live):
    if not prebuilt:
        accounts.fixed._lake("build", *accounts.MODULES)
    path = accounts.verify.ROOT / "examples/fixed/Permissions.lean"
    model = account_package.model(path)
    args = accounts.infer(model)
    files = accounts.emit(*args, deploy=True, conserve=True)
    size = accounts.check(model, files, deploy=True, conserve=True, condition=True)
    abi = {entry["name"]: entry for entry in json.loads(files["abi.json"])}
    assert [p["type"] for p in abi["allowance"]["inputs"]] == ["address", "address"]
    assert abi["allowance"]["outputs"] == [{"name": "", "type": "uint256"}]
    assert [p["type"] for p in abi["approve"]["inputs"]] == ["address", "uint256"]
    assert abi["approve"]["outputs"] == [{"name": "", "type": "bool"}]
    assert [p["type"] for p in abi["transferFrom"]["inputs"]] == ["address", "address", "uint256"]
    assert abi["transferFrom"]["outputs"] == [{"name": "", "type": "bool"}]
    assert [(p["type"], p["indexed"]) for p in abi["Approval"]["inputs"]] == [
        ("address", True), ("address", True), ("uint256", False)]
    print(f"Verified {size} bytes with Approval, Transfer, balances and conserved supply")
    if live:
        anvil(files, unlimited=True)

    finite = folder / path.name
    finite.write_text(path.read_text().replace(" unless max", ""))
    ordinary = account_package.model(finite)
    plain = accounts.emit(*accounts.infer(ordinary), deploy=True, conserve=True)
    assert accounts.check(ordinary, plain, deploy=True, conserve=True, condition=True)
    assert plain["runtime.hex"] != files["runtime.hex"]
    print("Replayed finite permissions, including the maximum")
    if live:
        anvil(plain, unlimited=False)

    # Different field order, names, no event, no return word.
    other = folder / "Grants.lean"
    other.write_text("""import FormalEVM.DSL.Fixed.Balances
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Grants (s, msg) {
  state permissions : Nat[address, address]
  state issued : Nat
  state shares : Nat[address]
  invariant sumsTo s.shares s.issued
  view available(source : address, delegate : address) : uint256 => s.permissions source delegate
  external grant(delegate : address, units : uint256) =>
    update s { permissions[msg.sender, delegate] = units }
  external draw(source : address, target : address, units : uint256) =>
    update s { permissions[source, msg.sender] -= units unless max, shares[target] += units, shares[source] -= units }
}
""")
    spec = account_package.model(other, legacy=True)
    rows = accounts.infer(spec)
    bare = accounts.emit(*rows, deploy=True, conserve=True)
    assert accounts.check(spec, bare, deploy=True, conserve=True, condition=True)
    print("Replayed renamed event-free grant and delegated movement with STOP")

    # Re-lift changed bytes, so a valid dispatch and trace are insufficient.
    emit = accounts.generate.Image.emit
    for before, after in (("36 LOAD CALLER", "4 LOAD CALLER"),
                          ("CALLER 0 STORE", "4 LOAD 0 STORE"),
                          ("CALLER 32 STORE", "36 LOAD 32 STORE"),
                          ("68 LOAD 4 LOAD", "36 LOAD 4 LOAD"),
                          ("DUP3 DUP2 1 ADD ISZERO 8 SHL SHR SWAP1", "DUP3 SWAP1")):
        with patch.object(accounts.generate.Image, "emit",
                          lambda image, text: emit(image, text.replace(before, after))):
            forged = accounts.emit(*rows, deploy=True, conserve=True)
        assert forged["runtime.hex"] != bare["runtime.hex"]
        reject(spec, forged, "obligations")
        print("Rejected altered assignment or debit", after)
    with patch.object(accounts.generate.Image, "emit", lambda image, text: emit(image, text.replace(
            "4 LOAD 0 STORE 36 LOAD", "36 LOAD 0 STORE 4 LOAD"))):
        swapped = accounts.emit(*rows, deploy=True, conserve=True)
    assert swapped["runtime.hex"] != bare["runtime.hex"]
    reject(spec, swapped, "obligations")
    print("Rejected swapped getter keys")
    altered = deepcopy(args)
    next(row for row in altered[-1] if row["name"] == "approve")["logs"][0]["args"][2][1] = ["arg", 0]
    reject(model, accounts.emit(*altered, deploy=True, conserve=True), "obligations")
    print("Rejected altered Approval payload")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    options = parser.parse_args()
    with TemporaryDirectory() as temp:
        run(Path(temp), options.prebuilt, options.anvil)
