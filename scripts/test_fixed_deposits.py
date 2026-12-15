"""Checked post-call accounting. Run with FIXED_ANVIL=1 for transaction traces."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as compiler
from fixed_fixture import fixed_builds
from test_fixed_sends import BASE, reject


def exercise(rpc, package):
    from allowance_fixture import encode
    from backend.generate import Image
    from fixed_token_fixture import TRUE, TokenFixture, check_call
    from run import MAX
    from scenario import word
    from static_forward import create

    f = TokenFixture(rpc, package, {"deposited()": ("view", ["uint256"]),
                                    "deposit(uint256)": ("nonpayable", [])})
    alice = rpc.call("eth_accounts")[1]
    deposit, deposited = f.tags["deposit"], f.tags["deposited"]

    def total(client, amount):
        rpc.check([
            ("eth_getStorageAt", [client, "0x1", "latest"], "0x"+word(amount)),
            ("eth_call", [{"to": client, "data": deposited}, "latest"], "0x"+word(amount)),
        ], "Deposits accounting")

    vault = f.install(f.deployer, f.token)
    f.fund(alice, 13)
    f.approve(alice, vault, 12)
    total(vault, 0)
    for n, cumulative in [(7, 7), (0, 7), (5, 12)]:
        child, = f.send(alice, vault, deposit+word(n), logs=[f.event("Transfer", alice, vault, n)])
        assert not check_call(child, "CALL", vault, f.token,
                              f.tags["transferFrom"]+encode((alice, vault, n)), TRUE)
        total(vault, cumulative)
    denied, = f.send(alice, vault, deposit+word(1), ok=False)
    assert not check_call(denied, "CALL", vault, f.token, f.tags["transferFrom"]+encode((alice, vault, 1)),
                          f.tags["ERC20InsufficientAllowance"]+encode((vault, 0, 1)), ok=False)
    total(vault, 12)

    # An ABI-only peer can acknowledge MAX. Its second call must succeed inside
    # the frame, then revert together with the parent's overflowing update.
    counter = Image()
    counter.emit("0 SLOAD 1 ADD 0 SSTORE 1 0 STORE 32 0 RETURN")
    peer = create(rpc, f.deployer, counter.link())
    client = f.install(f.deployer, peer)
    for n, ok, count in [(MAX, True, 1), (1, False, 1), (0, True, 2)]:
        child, = f.send(alice, client, deposit+word(n), ok=ok)
        assert not check_call(child, "CALL", client, peer,
                              f.tags["transferFrom"]+encode((alice, client, n)), TRUE)
        total(client, MAX)
        assert rpc.call("eth_getStorageAt", peer, "0x0", "latest") == "0x"+word(count)
    print("Deposits Cancun OK: real ERC-20, denied allowance, post-call overflow and rollback")


def main():
    with fixed_builds(), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src = BASE / "Deposits.lean"
        package = folder / src.stem
        files = compiler.run("build", src, package, "native")
        call, = json.loads(files["assumptions.json"])["calls"]
        assert call["writes"] == []
        effect = call["effect"]
        op, = effect["tests"]
        assert op == ["add", ["slot", 1], ["arg", 0]]
        assert effect["writes"] == [[1, ["temp", 0]]]
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, package)
        reject(src, folder / "subtract", "deposit", effect=effect | {"tests": [["sub", *op[1:]]]})
        reject(src, folder / "overwrite", "deposit", effect=None, writes=[[1, "arg0"]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    main()
