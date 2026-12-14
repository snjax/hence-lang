"""Replay four linked CREATEs and all Stable methods on a fresh Cancun chain.

Gas figures are receipt gasUsed (including intrinsic gas), one transaction
per sample. View gas is measured by sending transactions too. No code or
storage is installed by RPC. Use scripts/link_stable.py to verify the bundle.
"""
import argparse
import json
from pathlib import Path

from run import chain, check_gas_schedule, hexfile, intrinsic, toolchain
from stable import A, ABI, B, C, PAIRS, Profile, SCALE, UNIT, quote
from v1 import ETH, SUPPLY, amount, digest, words

ANVIL = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
ORDER = ["coinA", "coinB", "coinC", "pool"]


def deploy(h, folder, manifest):
    def image(key):
        code = hexfile(folder / (key + ".hex"))
        assert digest(code) == manifest["sha256"][key], key
        return code

    rpc = h.rpc
    assert manifest["create"] == {"sender": ANVIL, "nonce": 0, "order": ORDER}
    assert h.owner == ANVIL
    gas = {}
    for nonce, (key, profile) in enumerate(zip(ORDER, ("token", "six", "six", "stable"))):
        address = manifest["addresses"][key]
        assert rpc.call("eth_getTransactionCount", ANVIL, "latest") == hex(nonce)
        assert rpc.call("eth_getTransactionCount", address, "latest") == "0x0"
        assert rpc.call("eth_getCode", address, "latest") == "0x"
        creation = image(profile + ".creation")
        runtime = image(profile + ".runtime")
        if key == "pool":
            price = manifest["pool_deploy_gas_empty_access_list"]
            logs = []
        else:
            # Token.Creation.cost for a cold balance, plus init and deposit costs.
            price = (intrinsic(creation) + 32_000 + 2*((len(creation)+31)//32)
                     + 24_121 + 200*len(runtime))
            logs = [h.event(address, "Transfer", [0, ANVIL], SUPPLY)]
        tx = dict(h.tx(None, "0x" + creation.hex()), gas=hex(price))
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1" and receipt["contractAddress"] == address, receipt
        assert chain.logs(receipt) == logs and amount(receipt) == price
        assert rpc.call("eth_getCode", address, "latest") == "0x" + runtime.hex()
        assert rpc.call("eth_getTransactionCount", address, "latest") == "0x1"
        gas[key] = amount(receipt)
    assert rpc.call("eth_getTransactionCount", ANVIL, "latest") == "0x4"
    return gas


def history(h, addresses):
    assets = {A: addresses["coinA"], B: addresses["coinB"], C: addresses["coinC"]}
    pool = h.pool = addresses["pool"]
    h.ids["decimals"] = h.rpc.keccak(b"decimals()")[:10]
    for i, asset in assets.items():
        h.views([(asset, "decimals", (), 18 if i == A else 6),
                 (asset, "totalSupply", (), SUPPLY)])
    r, fees, limits = (dict.fromkeys(UNIT, 0) for _ in range(3))
    shares = 0
    gas, failures = {}, {}

    def state():
        checks = [(pool, "totalShares", (), shares)]
        for i, asset in assets.items():
            assert r[i] % UNIT[i] == 0
            balance = r[i]//UNIT[i] + fees[i]
            checks.extend([(pool, "reserves", (asset,), r[i]),
                           (pool, "adminFees", (asset,), fees[i]),
                           (asset, "balanceOf", (pool,), balance),
                           (asset, "balanceOf", (h.owner,), SUPPLY-balance),
                           (asset, "allowance", (h.owner, pool), limits[i])])
        h.views(checks)

    def fail(case, name, *args, steps=()):
        rc, calls = h.call(pool, name, *args, success=False)
        h.nested(calls, steps)
        assert not rc["logs"]
        failures[case] = amount(rc)
        state()

    state()
    lots = 10**9
    q = lots*SCALE
    # Finite approvals make rollback of both allowance debits observable.
    for i in (A, B):
        h.approve(assets[i], pool, SUPPLY)
        limits[i] = SUPPLY
    state()
    pulls = [(asset, True, q//UNIT[i], True) for i, asset in assets.items()]
    fail("thirdPull", "seed", lots, steps=[*pulls[:2], (assets[C], True, lots, False)])
    h.approve(assets[C], pool, SUPPLY)
    limits[C] = SUPPLY
    h.check_abi("seed", lots, target=pool)
    rc, calls = h.call(pool, "seed", lots)
    h.nested(calls, pulls)
    shares = 3*q
    logs = []
    for i, asset in assets.items():
        r[i] = q
        limits[i] -= q//UNIT[i]
        logs.append(h.event(asset, "Transfer", [h.owner, pool], q//UNIT[i]))
    assert chain.logs(rc) == logs + [h.event(pool, "Seed", [h.owner], shares)]
    gas["seed"] = amount(rc)
    state()
    fail("repeatSeed", "seed", lots)
    for n, (name, (i, j, _)) in enumerate(PAIRS.items(), 1):
        value = (n*ETH + 11*SCALE)//UNIT[i]
        paid, admin = quote(name, r, value)
        assert paid > 0
        h.check_abi(name, value, paid, target=pool)
        fail(name, name, value, paid+1)
        rc, calls = h.call(pool, name, value, paid, reply=words(paid))
        h.nested(calls, [(assets[i], True, value, True), (assets[j], False, paid, True)])
        assert chain.logs(rc) == [
            h.event(assets[i], "Transfer", [h.owner, pool], value),
            h.event(assets[j], "Transfer", [pool, h.owner], paid),
            h.event(pool, "Exchange", [h.owner, assets[i], assets[j]], value, paid, admin)]
        limits[i] -= value
        r[i] += value*UNIT[i]
        r[j] -= (paid+admin)*UNIT[j]
        fees[j] += admin
        gas[name] = amount(rc)
        state()

    def view(name, args, result):
        rc, calls = h.call(pool, name, *args, reply=words(result))
        assert not calls and not rc["logs"]
        return amount(rc)

    h.check_abi("totalShares", target=pool)
    gas["totalShares"] = view("totalShares", (), shares)
    for name, field in (("reserves", r), ("adminFees", fees)):
        h.check_abi(name, assets[A], target=pool)
        gas[name] = {label: view(name, (assets[i],), field[i])
                     for label, i in zip(ORDER[:3], (A, B, C))}
        h.views([(pool, name, (addr,), 0) for addr in (0, h.owner, 2**160-1)])
    state()
    assert len(gas) == 10 and set(gas) == {sig.split("(")[0] for sig in ABI}
    return gas, failures


def run(folder):
    manifest = json.loads((folder / "manifest.json").read_text())
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        h = Profile(rpc)
        creation = deploy(h, folder, manifest)
        gas, failures = history(h, manifest["addresses"])
    print(json.dumps({"deploy": creation, "calls": gas, "reverts": failures}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this benchmark with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?", default=toolchain.ROOT / ".work/LinkedStable")
    toolchain.activate()
    run(parser.parse_args().folder)
