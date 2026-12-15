"""Verify a checked quotation, both token legs and the resulting reserves."""
import argparse
from contextlib import nullcontext
import json
import os
from tempfile import TemporaryDirectory
from pathlib import Path

import fixed_views as compiler
from fixed_fixture import fixed_builds
from test_fixed_sends import BASE, reject


def fee_variant(folder):
    text = (BASE / "Product.lean").read_text().replace("contract Product ", "contract FeeProduct ")
    for a, b in [("x", "y"), ("y", "x")]:
        src = f"let d{b} ← checkedMax (d{b} * next{a.upper()} ≤ d{a} * s.{b})"
        assert text.count(src) == 1
        text = text.replace(src, f"let net ← checked (d{a} * 997)\n"
                            f"    let d{b} ← checkedMax (d{b} * (s.{a} * 1000 + net) ≤ net * s.{b})")
    src = folder / "FeeProduct.lean"
    src.write_text(text)
    return src


def reversed_variant(folder):
    text = (BASE / "Product.lean").read_text()
    for a, b in (("x", "y"), ("y", "x")):
        # Permit a zero payout. Otherwise the later positivity test could
        # hide a missing zero-denominator check (EVM DIV would return 0).
        for old, new in ((f"s.{a} + d{a}", f"d{a} + s.{a}"),
                         (f"d{a} * s.{b}", f"s.{b} * d{a}"),
                         (f"0 < d{b} ∧ ", "")):
            assert text.count(old) == 1
            text = text.replace(old, new)
    src = folder / "Product.lean"
    src.write_text(text)
    return src


def smoke(folder):
    """Replay the release's base certificate before the costlier linked proofs."""
    compiler.build_modules(*compiler.MIXED)
    for name, src in (("release", BASE / "Product.lean"), ("reversed", reversed_variant(folder))):
        pkg = folder / name
        files = compiler.generate_package("build", src, pkg, "z3", src.read_text(),
                                          mixed_built=True, expected_calls=100)
        # Both swaps divide by a sum which can be zero. Check the actual
        # lifted paths, including the rejection edge in each direction.
        assert files["Certificate.lean"].count(".calc .div ") == 2
        report = compiler.replay(files, "z3")
        compiler.finish("build", src, pkg, "z3", files, report)
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, pkg, probe=name)
        print(f"Product {name} base certificate passed", flush=True)


def exercise(rpc, package, fee=False, *, budgets=None, probe=None):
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

    def funded(method, payload):
        if budgets is None:
            return
        from test_fixed_funding import bound_transaction
        tx = bound_transaction(owner, pool, payload, budgets[method])
        f.base["gas"] = tx["gas"]
        if method not in checked:
            from test_fixed_funding import check_trace
            check_trace(rpc, method, tx, budgets[method], 2)
            checked.add(method)

    checked = set()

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

    for side, asset in (("X", x), ("Y", y)):
        assert not f.send(owner, pool, swap(side, 0, 0), ok=False)
        if probe == "reversed":
            # The quotient is still zero for 0/1, but now a token call
            # must be reached and fail for lack of approval.
            first, = f.send(owner, pool, swap(side, 1, 0), ok=False)
            assert not check_call(first, "CALL", pool, asset, pull(1),
                                  data("ERC20InsufficientAllowance(address,uint256,uint256)", pool, 0, 1), False)
    if probe:
        check(0, 0, 0, 0)
        return
    supply = data("supply(uint256,uint256)", 1000, 2000)
    approve(x, 2000)
    first, second = f.send(owner, pool, supply, ok=False)
    assert not check_call(first, "CALL", pool, x, pull(1000), TRUE)
    assert not check_call(second, "CALL", pool, y, pull(2000),
                          data("ERC20InsufficientAllowance(address,uint256,uint256)", pool, 0, 2000), False)
    check(0, 0, 2000, 0)
    approve(y, 3000)
    funded("supply(uint256,uint256)", supply)
    first, second = f.send(owner, pool, supply, logs=[
        log(x, "Transfer", owner, pool, 1000), log(y, "Transfer", owner, pool, 2000)])
    assert not check_call(first, "CALL", pool, x, pull(1000), TRUE)
    assert not check_call(second, "CALL", pool, y, pull(2000), TRUE)
    check(1000, 2000, 1000, 1000)

    for dx, minimum in ((100, 182), (MAX, 0), (MAX//2, 1), (0, 0)):
        assert not f.send(owner, pool, swap("X", dx, minimum), ok=False)
        check(1000, 2000, 1000, 1000)

    def trade(side, src, dst, n, amount):
        funded(f"sell{side}(uint256,uint256)", swap(side, n, amount))
        first, second = f.send(owner, pool, swap(side, n, amount), logs=[
            log(src, "Transfer", owner, pool, n), log(dst, "Transfer", pool, owner, amount)])
        assert not check_call(first, "CALL", pool, src, pull(n), TRUE)
        assert not check_call(second, "CALL", pool, dst, data("transfer(address,uint256)", owner, amount), TRUE)

    def quote(n, rx, ry):
        net = n * (997 if fee else 1000)
        return net * ry // (1000 * rx + net)

    # The fee changes both outputs at these inputs.
    n = 200 if fee else 100
    out = quote(n, 1000, 2000)
    back = quote(out, 2000-out, 1000+n)
    assert not f.send(owner, pool, swap("X", n, out+1), ok=False)
    trade("X", x, y, n, out)
    check(1000+n, 2000-out, 1000-n, 1000)
    assert not f.send(owner, pool, swap("Y", 1, 0), ok=False)
    assert not f.send(owner, pool, swap("Y", out, back+1), ok=False)
    trade("Y", y, x, out, back)
    check(1000+n-back, 2000, 1000-n, 1000-out)
    if budgets is not None:
        assert checked == set(budgets)
    print("Product: checked token calls, reserves, transfers, allowances and rollback")


def main(linked, fee=False):
    with (nullcontext() if linked else fixed_builds()), TemporaryDirectory() as directory:
        folder = Path(directory)
        src = fee_variant(folder) if fee else BASE / "Product.lean"
        pkg = folder / src.stem
        trust = "z3" if linked else "native"
        compiler.run("build", src, pkg, trust)
        if os.environ.get("FIXED_ANVIL") == "1":
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, pkg, fee)
        sends = json.loads((pkg / "assumptions.json").read_text())["calls"]
        sell = next(r for r in sends if r["name"] == "sellX")
        second, = sell["following"]
        second.pop("signature")
        assert second["args"] == ["sender", "temp5" if fee else "temp2"]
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
    parser.add_argument("--fee", action="store_true", help="use fee arithmetic and its deeper shared stack")
    parser.add_argument("--smoke", action="store_true", help="replay both Product operand orders with release settings")
    args = parser.parse_args()
    if args.smoke:
        if args.linked or args.fee:
            parser.error("--smoke runs the two base certificates only")
        with TemporaryDirectory() as tmp:
            smoke(Path(tmp))
    else:
        main(args.linked, args.fee)
