"""Verify local account moves, aliasing and conservation from a real deployment."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_accounts as accounts
from test_fixed_account_supply import reject
from test_fixed_account_updates import SHARES

MOVES = "import FormalEVM.DSL.Fixed.Transfer\n" + SHARES.replace("  external leavePool", """  external send(dst : address, n : uint256) => do
    let moved ← transferUnits s.balance msg.sender dst n
    update s { balance = moved }
  external leavePool""")


def anvil(files, event=None, *, ack=False):
    sys.path.insert(0, str(accounts.verify.ROOT / "bench"))
    from run import chain, word, toolchain
    toolchain.activate()
    with chain.anvil() as rpc:
        alice, bob, carol = rpc.call("eth_accounts")[:3]
        rc = rpc.send({"from": alice, "gas": hex(500000), "data": "0x" + files["creation.hex"].strip()})
        assert rc["status"] == "0x1"
        at = rc["contractAddress"]
        assert rpc.call("eth_getCode", at, "latest") == "0x" + files["runtime.hex"].strip()
        a, b, c = (int(owner, 16) for owner in (alice, bob, carol))
        enter, leave, send = (rpc.keccak(name)[:10] for name in (
            b"joinPool(uint256)", b"leavePool(uint256)", b"send(address,uint256)"))
        maximum = (1 << 256) - 1
        topic = rpc.keccak(f"{event}(address,address,uint256)".encode()) if event else None

        def call(caller, sig, *args, ok=True):
            data = sig + b"".join(map(word, args)).hex()
            expected = "0x" + (word(1).hex() if ok and ack and sig == send else "")
            assert rpc.query({"from": caller, "to": at, "data": data}) == (ok, expected)
            receipt = rpc.send({"from": caller, "to": at, "gas": hex(200000), "data": data})
            assert receipt["status"] == hex(int(ok))
            if not ok or topic is None:
                assert not receipt["logs"]
                return
            item, = receipt["logs"]
            owner = int(caller, 16)
            src = 0 if sig == enter else owner
            dst = args[0] if sig == send else owner if sig == enter else 0
            assert item["address"] == at
            assert item["topics"] == [topic, "0x" + word(src).hex(), "0x" + word(dst).hex()]
            assert item["data"] == "0x" + word(args[-1]).hex()

        def check(x, y, z):
            for who, amount in ((a, x), (b, y), (c, z)):
                data = "0x70a08231" + word(who).hex()
                assert rpc.query({"to": at, "data": data}) == (True, "0x" + word(amount).hex())
            assert rpc.query({"to": at, "data": "0x18160ddd"}) == (True, "0x" + word(x + y + z).hex())

        call(alice, send, a, 0)
        call(bob, send, a, 1, ok=False)
        call(alice, enter, maximum)
        call(alice, send, a, maximum)  # crediting first would overflow
        call(bob, enter, 1, ok=False)  # only the supply would overflow
        call(bob, leave, 1, ok=False)  # only the balance would underflow
        check(maximum, 0, 0)
        call(alice, send, c, 2)
        call(alice, send, b, 17)
        call(bob, send, b, 18, ok=False)  # self-transfer still checks the debit
        call(bob, send, a | (1 << 160), 1, ok=False)
        call(bob, send, a, ok=False)
        call(carol, send, a, 0)
        check(maximum - 19, 17, 2)
        call(bob, send, a, 17)
        call(carol, leave, 1)
        check(maximum - 2, 0, 1)
        print("Anvil checked full-width self-transfer, overdrafts, ABI rejection, third parties and burn")


def run(folder, prebuilt, live):
    if not prebuilt:
        accounts.fixed._lake("build", *accounts.MODULES)
    path = folder / "Shares.lean"
    path.write_text(MOVES)
    model = accounts.source(path, deploy=True)
    args = accounts.infer(model)
    files = accounts.emit(*args, deploy=True, conserve=True)
    print(f"Verified {accounts.check(model, files, deploy=True, conserve=True)} bytes including conservation")
    ordinary = accounts.emit(*args, deploy=True)
    assert len(files["runtime.hex"]) < len(ordinary["runtime.hex"])
    assert accounts.check(model, ordinary, deploy=True)
    if live:
        anvil(files)

    # Both artifacts below have matching bytes and lifted traces. The
    # obligation must fail on correspondence to the full balance function.
    with patch.object(accounts.Updates, "recipient", "4 LOAD 3 ADD"):
        wrong = accounts.emit(*args, deploy=True, conserve=True)
    assert wrong["runtime.hex"] != files["runtime.hex"]
    reject(model, wrong, "obligations")
    path.write_text(MOVES.replace("msg.sender dst n", "msg.sender msg.sender n"))
    wrong_model = accounts.source(path, deploy=True)
    same = accounts.emit(*accounts.infer(wrong_model), deploy=True, conserve=True)
    assert same["runtime.hex"] == files["runtime.hex"]
    reject(wrong_model, same, "obligations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true")
    parser.add_argument("--anvil", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.prebuilt, args.anvil)
