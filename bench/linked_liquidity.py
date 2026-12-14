"""Run the linked CREATE package on an empty, ephemeral Cancun chain."""
import argparse
import hashlib
import json
from pathlib import Path

from liquidity import Liquidity
from linked_deploy import net_permille
from run import MAX, chain, check_gas_schedule, hexfile, toolchain
from v1 import ETH, SUPPLY, amount, trades, words

ANVIL = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"


def run(folder):
    name, = [p for p in ("liquidity", "v1") if (folder / (p + ".creation.hex")).exists()]
    manifest = json.loads((folder / "manifest.json").read_text())
    assert manifest["create"] == {"sender": ANVIL, "nonce": 0, "order": ["assetA", "assetB", "pool"]}
    a, b, pool = [manifest["addresses"][key] for key in manifest["create"]["order"]]

    def image(key):
        code = hexfile(folder / (key + ".hex"))
        assert hashlib.sha256(code).hexdigest() == manifest["sha256"][key]
        return code

    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        h = Liquidity(rpc)
        h.pool = pool
        assert h.owner == ANVIL and rpc.call("eth_getTransactionCount", ANVIL, "latest") == "0x0"
        for token in (a, b):
            receipt = rpc.send(h.tx(None, "0x" + image("token.creation").hex()))
            assert receipt["status"] == "0x1" and receipt["contractAddress"] == token
            assert rpc.call("eth_getCode", token, "latest") == "0x" + image("token.runtime").hex()
            assert chain.logs(receipt) == [h.event(token, "Transfer", [0, ANVIL], SUPPLY)]
            assert amount(receipt) == 231713
        created, gas = h.deploy(image(name + ".creation"), image(name + ".runtime"))
        assert created == pool and gas == manifest["pool_deploy_gas_empty_access_list"]

        def state(x, y, shares, other=0, extra=0):
            h.views([(pool, "reservesA", (), x), (pool, "reservesB", (), y),
                     (pool, "totalShares", (), shares), (pool, "balanceOf", (h.owner,), shares-other),
                     (pool, "balanceOf", (h.other,), other), (a, "balanceOf", (pool,), x+extra),
                     (b, "balanceOf", (pool,), y)])

        def change(name, units, x, y):
            incoming = name != "remove"
            args = (x, y) if name == "seed" else (units, x, y)
            rc, calls = h.call(pool, name, *args)
            h.nested(calls, [(a, incoming, x, True), (b, incoming, y, True)])
            event = {"seed": "Seed", "provide": "Provided", "remove": "Removed"}[name]
            parties = [h.owner, pool] if incoming else [pool, h.owner]
            assert chain.logs(rc) == [h.event(a, "Transfer", parties, x), h.event(b, "Transfer", parties, y),
                                      h.event(pool, event, [h.owner], *args)]

        state(0, 0, 0)
        h.approve(a, pool, MAX)
        x, y = 20*ETH, 37*ETH
        # The first token call succeeds. Failure of the second must roll back both.
        rc, calls = h.call(pool, "seed", x, y, success=False)
        h.nested(calls, [(a, True, x, True), (b, True, y, False)])
        assert not rc["logs"]
        state(0, 0, 0)
        h.approve(b, pool, MAX)
        change("seed", None, x, y)
        h.send(pool, 17, asset=a)
        state(x, y, x, extra=17)
        if name == "liquidity":
            change("provide", x, x, y)
            h.send(h.other, x, asset=pool)
            state(2*x, 2*y, 2*x, x, extra=17)
            with h.second():
                change("remove", x, x, y)
        else:
            rc, calls = h.call(pool, "seed", 13, 21, success=False)
            assert not calls and not rc["logs"]
        state(x, y, x, extra=17)
        shares = x
        rate = net_permille(manifest, "V1" if name == "v1" else "Liquidity")
        for method, n, limit, dx, dy, forward, x, y in trades(x, y, net_permille=rate):
            paid, sent = (a, b) if forward else (b, a)
            rc, calls = h.call(pool, method, n, limit, reply=words(limit))
            h.nested(calls, [(paid, True, dx, True), (sent, False, dy, True)])
            assert chain.logs(rc)[-1] == h.event(pool, "Swap", [h.owner, paid], dx, dy)
            state(x, y, shares, extra=17)
        if name == "liquidity":
            change("remove", shares, x, y)
            state(0, 0, 0, extra=17)
            change("seed", None, 13, 21)
            state(13, 21, 13, extra=17)
        count = 12 if name == "liquidity" else 9
        print(f"Three consecutive CREATEs, {gas} pool deployment gas, all {count} {name} methods passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this benchmark with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?", default=toolchain.ROOT / ".work/PoolLink")
    toolchain.activate()
    run(parser.parse_args().folder)
