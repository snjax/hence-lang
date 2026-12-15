"""Verify a checked quotation, both token legs and the resulting reserves."""
import argparse
import json
import os
from tempfile import TemporaryDirectory
from pathlib import Path

import fixed_views as compiler
from test_fixed_sends import BASE, reject


def exercise(rpc, package):
    from allowance_fixture import encode, ROOT
    from fixed_token_fixture import TRUE, TokenChain, check_call
    from run import hexfile, MAX
    from scenario import word
    from static_forward import create

    f = TokenChain(rpc)
    owner = f.deployer
    mint = "0x"+hexfile(ROOT / "backend/token.creation.hex").hex()
    x, y = [rpc.send(dict(f.base, data=mint))["contractAddress"] for _ in range(2)]
    for asset in (x, y):
        assert rpc.call("eth_getCode", asset, "latest") == "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex()
    pool = create(rpc, owner, hexfile(package / "runtime.hex"),
                  hexfile(package / "creation.hex")+bytes.fromhex(encode([x, y])))

    def data(sig, *args):
        return rpc.keccak(sig.encode())[:10]+encode(args)

    def log(token, name, src, dst, n):
        return dict(address=token, topics=[rpc.keccak(f"{name}(address,address,uint256)".encode()),
                                           "0x"+word(src), "0x"+word(dst)], data="0x"+word(n))

    def approve(token, n):
        assert not f.send(owner, token, data("approve(address,uint256)", pool, n), reply=TRUE,
                          logs=[log(token, "Approval", owner, pool, n)])

    def pull(n):
        return data("transferFrom(address,address,uint256)", owner, pool, n)

    def check(rx, ry, ax, ay):
        reads = []
        for asset, suffix, r, a in ((x, "X", rx, ax), (y, "Y", ry, ay)):
            for target, call, n in (
                (pool, data(f"reserve{suffix}()"), r),
                (asset, data("balanceOf(address)", pool), r),
                (asset, data("balanceOf(address)", owner), 10**24-r),
                (asset, data("allowance(address,address)", owner, pool), a),
            ):
                reads.append(("eth_call", [{"to": target, "data": call}, "latest"], "0x"+word(n)))
        rpc.check(reads, "Product reserve, balance and allowance")

    def swap(side, n, minimum):
        return data(f"sell{side}(uint256,uint256)", n, minimum)

    assert not f.send(owner, pool, swap("X", 0, 0), ok=False)
    supply = data("supply(uint256,uint256)", 1000, 2000)
    approve(x, 2000)
    first, second = f.send(owner, pool, supply, ok=False)
    assert not check_call(first, "CALL", pool, x, pull(1000), TRUE)
    assert not check_call(second, "CALL", pool, y, pull(2000),
                          data("ERC20InsufficientAllowance(address,uint256,uint256)", pool, 0, 2000), False)
    check(0, 0, 2000, 0)
    approve(y, 3000)
    first, second = f.send(owner, pool, supply, logs=[
        log(x, "Transfer", owner, pool, 1000), log(y, "Transfer", owner, pool, 2000)])
    assert not check_call(first, "CALL", pool, x, pull(1000), TRUE)
    assert not check_call(second, "CALL", pool, y, pull(2000), TRUE)
    check(1000, 2000, 1000, 1000)

    for dx, minimum in ((100, 182), (MAX, 0), (MAX//2, 1), (0, 0)):
        assert not f.send(owner, pool, swap("X", dx, minimum), ok=False)
        check(1000, 2000, 1000, 1000)

    def trade(side, src, dst, n, amount):
        first, second = f.send(owner, pool, swap(side, n, amount), logs=[
            log(src, "Transfer", owner, pool, n), log(dst, "Transfer", pool, owner, amount)])
        assert not check_call(first, "CALL", pool, src, pull(n), TRUE)
        assert not check_call(second, "CALL", pool, dst, data("transfer(address,uint256)", owner, amount), TRUE)

    trade("X", x, y, 100, 181)
    check(1100, 1819, 900, 1000)
    assert not f.send(owner, pool, swap("Y", 1, 0), ok=False)
    trade("Y", y, x, 181, 99)
    check(1001, 2000, 900, 819)
    print("Product: checked token calls, reserves, transfers, allowances and rollback")


def main(linked):
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        src, pkg = BASE / "Product.lean", folder / "Product"
        trust = "z3" if linked else "native"
        compiler.run("build", src, pkg, trust)
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, pkg)
        sends = json.loads((pkg / "assumptions.json").read_text())["calls"]
        sell = next(r for r in sends if r["name"] == "sellX")
        second, = sell["following"]
        second.pop("signature")
        assert second["args"] == ["sender", "temp2"]
        # Regenerate all hints from a bytecode candidate paying the input amount.
        reject(src, folder / "overpay", "sellX", following=[second | {"args": ["sender", "arg0"]}])
        # Retain a shared path, but give the reverse direction the wrong
        # permutation of the token keys. Both dispatch edges must be checked.
        reject(src, folder / "same-assets", "sellY", target=sell["target"], following=[second])
        if linked:
            import fixed_property
            import fixed_token_link
            fixed_property.prove(src, "x * y", folder / "ProductBound.lean", pkg, trust=trust)
            fixed_token_link.link(src, pkg, folder / "ProductLink.lean", trust=trust)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="include Z3 product and ERC-20 proofs")
    main(parser.parse_args().linked)
