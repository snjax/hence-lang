"""Exercise two directions of the same observed-reserve transition."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_roles
import fixed_views
from test_fixed_measured_swap import launch
from test_fixed_sends import BASE, reject

SOURCE = BASE / "MeasuredMarket.lean"


def exercise(rpc, package, *, distinct=False):
    from allowance_fixture import encode, execute, hexfile, word
    from fixed_token_fixture import TRUE, check_call
    f, coins, pool, data, log = launch(rpc, package)
    owner = f.deployer
    if distinct:
        init = hexfile(package / "creation.hex").hex()
        for addr in (0, coins[0], (1 << 160) - 1):
            tx = dict(f.base, data="0x" + init + encode((addr, addr)))
            execute(rpc, tx, (False, "0x"))
        print("Deployment rejected equal token addresses, including zero and the largest address")
    read = data("balanceOf(address)", pool)
    spent = data("allowance(address,address)", owner, pool)

    # The shared transition is internal, even with a full valid tuple.
    assert not f.send(owner, pool, data("exchange(address,address,uint256,uint256)", *coins, 1, 0), ok=False)
    frames = f.send(owner, pool, data("sellX(uint256,uint256)", 1, 0), ok=False)
    assert len(frames) == 1
    assert not check_call(frames[0], "STATICCALL", pool, coins[0], read, "0x"+word(0))

    reserves = [1000, 2000]
    limits = [500, 500]
    for asset, amount, limit in zip(coins, reserves, limits, strict=True):
        assert not f.send(owner, asset, data("transfer(address,uint256)", pool, amount), reply=TRUE,
                          logs=[log(asset, "Transfer", owner, pool, amount)])
        assert not f.send(owner, asset, data("approve(address,uint256)", pool, limit), reply=TRUE,
                          logs=[log(asset, "Approval", owner, pool, limit)])

    def exchange(i, n, extra=0):
        j = 1-i
        x, y = reserves[i], reserves[j]
        src, dst = coins[i], coins[j]
        # Find the largest admissible output independently by search.
        def allowed(q):
            return (1000*x + 997*n)*(y-q) >= 1000*x*y

        dy = max(q for q in range(y+1) if allowed(q))
        minimum = dy+extra
        success = dy > 0 and dy >= minimum and n <= limits[i]
        logs = [log(src, "Transfer", owner, pool, n), log(dst, "Transfer", pool, owner, dy)] if success else []
        sell = ("sellX", "sellY")[i]+"(uint256,uint256)"
        calls = f.send(owner, pool, data(sell, n, minimum), ok=success, logs=logs)
        assert len(calls) == (3 if n > limits[i] else 5 if success else 4)
        assert not check_call(calls[0], "STATICCALL", pool, src, read, "0x"+word(x))
        assert not check_call(calls[1], "STATICCALL", pool, dst, read, "0x"+word(y))
        transfer = data("transferFrom(address,address,uint256)", owner, pool, n)
        if n > limits[i]:
            error = data("ERC20InsufficientAllowance(address,uint256,uint256)", pool, limits[i], n)
            assert not check_call(calls[2], "CALL", pool, src, transfer, error, False)
        else:
            assert not check_call(calls[2], "CALL", pool, src, transfer, TRUE)
            assert not check_call(calls[3], "STATICCALL", pool, src, read, "0x"+word(x+n))
        if success:
            assert not check_call(calls[4], "CALL", pool, dst, data("transfer(address,uint256)", owner, dy), TRUE)
            reserves[i], reserves[j] = x+n, y-dy
            limits[i] -= n
            assert reserves[i]*reserves[j] >= x*y and not allowed(dy+1)
        rpc.check([("eth_call", [{"to": coin, "data": query}, "latest"], "0x"+word(expected))
                   for k, coin in enumerate(coins) for query, expected in [(read, reserves[k]), (spent, limits[k])]],
                  "pool reserves and allowances after settlement or rollback")
        return dy, success

    assert exchange(0, 100, 1) == (181, False)
    assert exchange(0, 100) == (181, True)
    assert exchange(1, 1) == (0, False)
    assert exchange(1, 140)[1]
    assert not exchange(1, 0)[1]
    assert not exchange(0, 401)[1]
    assert exchange(0, 400)[1]
    assert exchange(1, 360)[1]
    assert limits == [0, 0]
    print("Ten market traces, both directions, maximum payouts and reverted debits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path)
    parser.add_argument("--anvil", action="store_true")
    parser.add_argument("--distinct", action="store_true", help="check DistinctMarket including deployment")
    args = parser.parse_args()
    source = BASE / "DistinctMarket.lean" if args.distinct else SOURCE
    if not __debug__:
        parser.error("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        package = args.package or root / "package"
        if not args.package:
            fixed_views.run("build", source, package, "native")
        abi = json.loads((package / "abi.json").read_text())
        assert [e["name"] for e in abi if e["type"] == "function"] == ["sellX", "sellY"]
        rows = json.loads((package / "assumptions.json").read_text())["calls"]
        assert len(rows) == 2
        for i, row in enumerate(rows):
            assert row["reads"] == [0, 1, 3]
            assert [step["target"] for step in [row, *row["following"]]] == [i, 1-i, i, i, 1-i]
        if args.anvil:
            from allowance_fixture import chain
            with chain.anvil() as rpc:
                exercise(rpc, package, distinct=args.distinct)
        proof = root / "Linked.lean"
        rules = [("sellX", "coinX", "coinY", 997, 1000), ("sellY", "coinY", "coinX", 997, 1000)]
        pairs = [("coinX", "coinY")] if args.distinct else []
        fixed_roles.link(source, package, [], ["coinX", "coinY"], proof, trust="native",
                         products=rules, distinct=pairs)
        delivery = proof.read_text().split("def Delivery : Prop :=")[-1].split("#eval", 1)[0]
        assert delivery.count("Timed.TokenHistory ") == delivery.count("Timed.DialogueHistory ") == 1
        assert delivery.count("Timed.ProductHistory ") == len(rules)
        field = f"_root_.ClientDSL.{source.stem}.State"
        assert delivery.count("Timed.DeployedApart ") == len(pairs)
        if args.distinct:
            assert f"{source.stem}.init {field}.coinX {field}.coinY" in delivery
        for name, src, dst, fee, scale in rules:
            assert f'"{name}" {field}.{src} {field}.{dst} {fee} {scale}' in delivery
        following = rows[1]["following"]
        for step in following:
            del step["signature"]
        fee, = (op for op in following[-1]["before"] if op[-1] == ["lit", 997])
        fee[-1] = ["lit", 1000]
        reject(source, root / "wrong-fee", "sellY", following=following)


if __name__ == "__main__":
    main()
