"""Rebuild a changed Exchange fee, verify the package and exercise it on Cancun.

    PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_market_fee.py [--model]
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import verify_market as market
from test_hence_market import hence
from test_atomic_factory import child_address, raw
from backend.atomic_factory import build as factory
from run import chain, check_gas_schedule, hexfile, isolated, word

def rebuild(work, fee, engine):
    net, scale = fee
    model = engine == "market"
    flags = ("--engine", engine, "--trust", "native")
    explain = flags if model else flags[:-2]
    source, folder = work / "sources", work / "package"
    files = market.read(market.ROOT / "examples/historical", market.SOURCES)
    assert b"997" in files["Exchange.hence"]
    files["Exchange.hence"] = (files["Exchange.hence"].replace(b"997", str(net).encode())
                               .replace(b"1000", str(scale).encode()))
    market.write(files, source)
    description = hence(work, "explain", source, *explain)
    standard = hence(work, "explain", market.ROOT / "examples/historical", *explain)
    assert f"Swap fee  1 - {net}/{scale}" in description
    assert ("Market.ModelDelivery" if model else "PARTIAL") in description
    if model:
        hence(work, "explain", source, *flags[:-2], reject=True)
    assert description.split("Methods  ")[1] == standard.split("Methods  ")[1]
    checked = None
    for action in ("build", "verify"):
        report = json.loads(hence(work, action, source, folder, *flags).splitlines()[-1])
        assert report["scope"] == ("Market.ModelDelivery" if model else "market-linked-slices")
        assert report["trust"]["policy"] == "native"
        assert report["swapFee"] == {"net": net, "scale": scale}
        assert report["sha256"] == {f.name: sha256(f.read_bytes()).hexdigest() for f in folder.iterdir()}
        assert market.read(folder, market.SOURCES) == files
        assert checked is None or report == checked
        checked = report
        print(action, engine, report["swapFee"], flush=True)

    images = tuple(market.images(market.read(folder, market.IMAGES)))
    import test_fee_history
    test_fee_history.exercise(folder, fee=fee, engine=engine, verify=model)
    # Substitute a coherent old image pair, keeping the new DSL and ABI.
    for name, current in zip(market.IMAGES, images, strict=True):
        previous = hexfile(market.ROOT / "backend" / ("market." + name))
        assert previous != current, name
        (folder / name).write_text(raw(previous) + "\n")
    out = hence(work, "verify", source, folder, *flags, reject=True)
    assert ("type mismatch" in out.lower() if model else "Market images differ from recompilation" in out), out
    return images


def exercise(rpc, images, fee):
    net, scale = fee
    check_gas_schedule(rpc)
    sender = rpc.call("eth_accounts")[0]
    base = {"from": sender, "gas": hex(6_000_000)}

    def deploy(boot, runtime):
        receipt = rpc.send(dict(base, data=raw(boot)))
        assert receipt["status"] == "0x1", receipt
        addr = receipt["contractAddress"]
        assert rpc.call("eth_getCode", addr, "latest") == raw(runtime)
        return addr

    def call(target, sig, *args, value=0):
        data = rpc.keccak(sig.encode())[:10] + "".join(word(arg).hex() for arg in args)
        return dict(base, to=target, data=data, value=hex(value))

    def send(tx, expected):
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1", receipt
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace["output"] == raw(word(expected)), trace

    # The historical initial deposit calls back into getExchange. Use a real
    # factory so the setup path and registry are exercised without state overrides.
    token = deploy(*(hexfile(market.ROOT / "backend" / ("token." + name)) for name in market.IMAGES))
    boot, runtime = images
    registry = deploy(*factory(boot))
    pool = child_address(rpc, registry, 1)
    addr = int(pool, 16)
    send(call(registry, "createExchange(address)", int(token, 16)), addr)
    assert rpc.call("eth_getCode", pool, "latest") == raw(runtime)
    eth, tokens = net * 10**15, net * 3 * 10**15
    deadline = 1 << 40
    send(call(token, "approve(address,uint256)", addr, 3 * tokens), 1)
    send(call(pool, "addLiquidity(uint256,uint256,uint256)", 1, tokens, deadline, value=eth), eth)

    def reserves(e, t):
        assert int(rpc.call("eth_getBalance", pool, "latest"), 16) == e
        assert rpc.query(call(token, "balanceOf(address)", addr)) == (True, raw(word(t)))

    reserves(eth, tokens)
    for direction, x, y in (("EthToToken", eth, tokens), ("TokenToEth", tokens, eth)):
        for kind in ("Input", "Output"):
            exact_in = kind == "Input"
            n = x // 7 if exact_in else y // 2

            def price(net, scale):
                if exact_in:
                    return n * net * y // (x * scale + n * net)
                # The chosen reserves make the quotient exact at the new
                # rate, distinguishing floor + 1 from rounding up.
                return x * n * scale // ((y - n) * net) + 1

            expected = price(net, scale)
            assert expected != price(997, 1000)
            if not exact_in:
                assert x * n * scale % ((y - n) * net) == 0
            getter = f"get{direction}{kind}Price(uint256)"
            assert rpc.query(call(pool, getter, n)) == (True, raw(word(expected))), getter
            sold, bought = (n, expected) if exact_in else (expected, n)
            method = direction[0].lower() + direction[1:] + "Swap" + kind
            with isolated(rpc):
                if direction == "EthToToken":
                    tx = call(pool, method + "(uint256,uint256)", bought, deadline, value=sold)
                    send(tx, expected)
                    reserves(eth + sold, tokens - bought)
                else:
                    args = (sold, bought) if exact_in else (bought, sold)
                    tx = call(pool, method + "(uint256,uint256,uint256)", *args, deadline)
                    send(tx, expected)
                    reserves(eth - bought, tokens + sold)
            print(getter, expected, "matched", method, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", action="store_true", help="certify Market.ModelDelivery and the receipt history")
    model = parser.parse_args().model
    # Both operands contain a zero byte. This also changes deployment gas.
    fee = (768, 1024) if model else (998, 1000)
    with TemporaryDirectory() as tmp:
        pair = rebuild(Path(tmp), fee, "market" if model else "market-slices")
    with chain.anvil() as node:
        exercise(node, pair, fee)
