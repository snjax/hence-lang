"""Check named Fixed peers in Lean. Set FIXED_ANVIL=1 to replay on Cancun."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as compiler
from fixed_fixture import fixed_builds
from test_fixed_sends import BASE, reject


SIGNATURE = "settle(address,uint256)"
TAG = 0x15afd409


def exercise(rpc, package):
    from allowance_fixture import encode
    from backend.generate import Image
    from fixed_token_fixture import TRUE, TokenFixture, check_call
    from run import MAX
    from scenario import word
    from static_forward import create

    f = TokenFixture(rpc, package, {"settled()": ("view", ["uint256"]),
                                    "record(uint256)": ("nonpayable", [])})
    alice, bob = rpc.call("eth_accounts")[1:3]
    record, settled = f.tags["record"], f.tags["settled"]
    settle = rpc.keccak(SIGNATURE.encode())[:10]
    assert int(settle, 16) == TAG

    # A real ERC-20 has no settle method. The ABI-only client must propagate failure.
    wrong = f.install(f.deployer, f.token)
    child, = f.send(alice, wrong, record + word(7), ok=False)
    assert not check_call(child, "CALL", wrong, f.token, settle + encode((alice, 7)), ok=False)

    # A 96-byte control message configures the reply word, size and revert flag.
    # On settle, try to observe the locked view and write both arguments before
    # replying. Failed acknowledgement must roll back even a successful child's writes.
    service = Image()
    service.emit(f"""
        SIZE 96 EQ @set JUMPI
        {settled} 0 STORE 0 0 4 28 CALLER 70000 STATICCALL POP
        4 LOAD 3 SSTORE 36 LOAD 4 SSTORE
        0 SLOAD 0 STORE 2 SLOAD @fail JUMPI 1 SLOAD 0 RETURN
        fail: DEST 1 SLOAD 0 REVERT
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE 64 LOAD 2 SSTORE STOP
    """)
    peer = create(rpc, f.deployer, service.link())
    client = f.install(f.deployer, peer)

    def state(owner, last):
        rpc.check([
            ("eth_getStorageAt", [client, "0x0", "latest"], "0x" + word(peer)),
            ("eth_getStorageAt", [client, "0x1", "latest"], "0x" + word(last)),
            ("eth_call", [{"to": client, "data": settled}, "latest"], "0x" + word(last)),
            ("eth_getStorageAt", [peer, "0x3", "latest"], "0x" + word(owner)),
            ("eth_getStorageAt", [peer, "0x4", "latest"], "0x" + word(last)),
        ], "Settlement and Clearing")

    owner = last = 0
    state(owner, last)
    assert not f.send(alice, client, record + word(7)[:-2], ok=False)
    for sender, n, value, size, reverted in [
        (alice, 17, 1, 32, False),
        (bob, 18, 0, 32, False),
        (bob, 19, 2, 32, False),
        (bob, 20, 257, 32, False),
        (bob, 21, 0, 0, False),
        (bob, 22, 256, 31, False),
        (bob, 23, 1, 33, False),
        (bob, 24, 1, 64, False),
        (bob, 25, 1, 32, True),
        (bob, MAX, 1, 32, False),
        (alice, 0, 1, 32, False),
    ]:
        assert not f.send(f.deployer, peer, "0x" + encode((value, size, reverted)))
        reply = "0x" + encode((value, 0))[:2*size]
        ok = not reverted and reply == TRUE
        # Valid trailing bytes on the outer call must not leak into settle calldata.
        data = record + word(n) + ("cafe" if sender == bob else "")
        child, = f.send(sender, client, data, ok=ok)
        callback, = check_call(child, "CALL", client, peer, settle + encode((sender, n)),
                               reply, not reverted)
        assert not check_call(callback, "STATICCALL", peer, client, settled, ok=False)
        if ok:
            owner, last = sender, n
        state(owner, last)
    print("Settlement Cancun OK: settle calldata, locked callback, strict true and rollback")


def main():
    with fixed_builds(), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src = BASE / "Settlement.lean"
        package = folder / src.stem
        files = compiler.run("build", src, package, "native")
        note = json.loads(files["assumptions.json"])
        assert note["profile"] == "abi-only" and note["requires"] == "Coverage.SupportedSeries"
        assert note["totality"] == "Timed.TotalWithPeers" and "Timed.TotalWithPeers " in files["Expected.lean"]
        assert note["acknowledgement"] == "true-only" and not note["staticcalls"]
        assert note["calls"] == [{
            "name": "record", "types": ["uint256"], "target": 0, "signature": SIGNATURE,
            "tag": TAG, "args": ["sender", "arg0"], "writes": [[1, "arg0"]],
        }]
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, package)
        reject(src, folder / "wrongSelector", "record", tag=TAG ^ 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions are required")
    main()
