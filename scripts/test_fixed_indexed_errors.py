"""Replay typed guards against caller cells and ABI-indexed cells in the same ledger."""
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, encode, execute, hexfile, word
import fixed_views as compiler


def exercise(rpc, package):
    issuer, bob, carol = rpc.call("eth_accounts")[:3]
    runtime, boot = (hexfile(package / f"{name}.hex") for name in ("runtime", "creation"))
    base = {"from": issuer, "gas": hex(500000)}
    init = execute(rpc, dict(base, data="0x" + boot.hex() + word(12)), (True, "0x" + runtime.hex()))
    base["to"] = init["contractAddress"]

    def payload(signature, *args):
        return rpc.keccak(signature.encode())[:10] + encode(args)

    def issue(owner, n):
        return payload("issue(address,uint256)", owner, n)

    def burn(n):
        return payload("burn(uint256)", n)

    def check(balances):
        for who, n in zip((issuer, bob, carol), balances, strict=True):
            read = payload("balanceOf(address)", who)
            assert rpc.query(dict(base, data=read)) == (True, "0x" + word(n))
        read = payload("totalSupply()")
        assert rpc.query(dict(base, data=read)) == (True, "0x" + word(sum(balances)))

    def success(sender, data, event, owner, n):
        tx = dict(base, data=data, **{"from": sender})
        assert rpc.query(tx) == (True, "0x")
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1"
        log, = receipt["logs"]
        assert log["address"] == base["to"] and log["data"] == "0x" + word(n)
        assert log["topics"] == [rpc.keccak((event + "(address,uint256)").encode()), "0x" + word(owner)]

    def reject(sender, data, reason="0x"):
        execute(rpc, dict(base, data=data, **{"from": sender}), (False, reason))

    def occupied(who, n):
        return payload("Occupied(address,uint256)", who, n)

    check((12, 0, 0))
    reject(issuer, issue(issuer, 1), occupied(issuer, 12))
    # Dirty ABI input must be rejected before authorization or storage access.
    reject(bob, issue(int(issuer, 16) + 2**160, 7))
    reject(bob, issue(issuer, 7), payload("Unauthorized(address)", bob))
    reject(issuer, issue(bob, 2**256 - 1))
    check((12, 0, 0))
    success(issuer, issue(bob, 7), "Issue", bob, 7)
    reject(issuer, issue(bob, 1), occupied(bob, 7))
    reject(bob, burn(8), payload("Insufficient(address,uint256,uint256)", bob, 7, 8))
    check((12, 7, 0))
    success(bob, burn(7), "Burn", bob, 7)
    check((12, 0, 0))
    success(issuer, issue(bob, 3), "Issue", bob, 3)
    check((12, 3, 0))
    print("Verified indexed errors, address admission, overflow rollback, events and supply on Anvil")


def main():
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    src = ROOT / "examples/fixed/Credits.lean"
    with TemporaryDirectory() as folder:
        package = Path(folder) / src.stem
        compiler.run("build", src, package, "native")
        compiler.run("verify", src, package, "native")
        assert not (package / "assumptions.json").exists()
        with chain.anvil() as rpc:
            exercise(rpc, package)


if __name__ == "__main__":
    main()
