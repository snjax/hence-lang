"""Verify two dynamically keyed balances, including aliasing and typed failures."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import verify_auto as check
from test_auto import trial
from test_auto_branches import ops

MAX = 2**256 - 1
TRANSFER = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"
INSUFFICIENT = "0x92665351"
OVERFLOW = "0x0c21b20e"


def credit_sender(image):
    # The only SUB in transfer is the debit on the distinct-owner path.
    # ADD has the same length and arity, keeping both dispatch and guards intact.
    pc, = [i for i, op in ops(image.runtime, image.starts[2]) if op == 0x03]
    image.runtime = image.runtime[:pc] + b"\x01" + image.runtime[pc+1:]


def transactions(rpc, init, runtime, *, faulty=False):
    from auto_tune import GAS, send
    alice, bob = rpc.call("eth_accounts")[:2]
    _, address, deployed = send(rpc, {"from": alice, "gas": hex(GAS), "data": "0x" + init.hex()})
    assert deployed["result"] == "success" and deployed["output"] == "0x" + runtime.hex()
    assert rpc.call("eth_getCode", address, "latest") == deployed["output"]

    def key(account):
        return f"{int(account, 16):064x}"

    def expect(sender, data, output, *, error=False, logs=()):
        _, _, result = send(rpc, {"from": sender, "gas": hex(GAS), "to": address, "data": data})
        assert result == dict(result="revert" if error else "success", output=output, logs=list(logs)), result

    def balances(a, b):
        for owner, value in ((alice, a), (bob, b)):
            expect(alice, "0x70a08231" + key(owner), f"0x{value:064x}")

    def transfer(src, dst, amount, error=None):
        data = f"0xa9059cbb{key(dst)}{amount:064x}"
        if error:
            expect(src, data, f"{error}{amount:064x}", error=True)
        else:
            event = dict(address=address, data=f"0x{amount:064x}",
                         topics=[TRANSFER, "0x" + key(src), "0x" + key(dst)])
            expect(src, data, f"0x{1:064x}", logs=[event])

    balances(0, 0)
    expect(alice, f"0xe65a0117{10:064x}", "0x")
    transfer(alice, bob, 4)
    if faulty:
        balances(14, 4)
        return
    balances(6, 4)
    transfer(alice, alice, 3)
    balances(6, 4)
    transfer(alice, alice, 7, INSUFFICIENT)
    balances(6, 4)
    expect(bob, f"0xe65a0117{MAX-4:064x}", "0x")
    transfer(bob, bob, MAX)
    balances(6, MAX)
    transfer(alice, bob, 1, OVERFLOW)
    transfer(alice, bob, 7, INSUFFICIENT)
    transfer(alice, bob, 0)
    balances(6, MAX)


def main(anvil):
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        source = check.ROOT / "examples/auto/Rewards.hence"
        package = auto.build(source, base / "Rewards")
        check.verify(source, package)
        bad = trial(base / "mutant", "credit sender", source.read_bytes(), fault=credit_sender, reject=True)
        if anvil:
            from auto_tune import sandbox
            init = check.literal(package, "creation.hex", 49152)
            runtime = check.literal(package, "runtime.hex", 24576)
            assert init.endswith(runtime) and len(bad.runtime) == len(runtime)
            with sandbox() as (rpc, _, _):
                transactions(rpc, init, runtime)
                transactions(rpc, init[:-len(runtime)] + bad.runtime, bad.runtime, faulty=True)
            print("Confirmed transfer receipts, aliasing, typed errors and faulty debit on Anvil")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--anvil", action="store_true", help="also replay transactions on the pinned Cancun node")
    main(cli.parse_args().anvil)
