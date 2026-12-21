"""Replay four linked CREATEs and all Stable methods on a fresh Cancun chain.

Gas figures are receipt gasUsed (including intrinsic gas), one transaction
per sample. View gas is measured by sending transactions too. No code or
storage is installed by RPC. Use scripts/link_stable.py to verify the bundle.
"""
import argparse
import json
from pathlib import Path

from linked_deploy import Package, STABLE
from run import MAX, chain, check_gas_schedule, toolchain
from stable import A, ABI, B, C, PAIRS, Profile, SCALE, UNIT, quote
from v1 import ETH, SUPPLY, amount, words


def history(h, addresses, extended=False, *, price=quote):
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
    if extended:
        fail("zero", "seed", 0)
        fail("overflow", "seed", MAX)
        fail("empty", "swapAB", 1, 1)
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
    if extended:
        fail("dust", "swapAB", 1, 1)
        fail("noMinimum", "swapCA", 1, 0)

    def swap(name, value, large=False):
        i, j, _ = PAIRS[name]
        paid, admin = price(name, r, value)
        assert paid > 0
        if not large:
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
        gas[("large." if large else "") + name] = amount(rc)
        state()

    for n, (name, (i, _, _)) in enumerate(PAIRS.items(), 1):
        swap(name, (n*ETH + 11*SCALE)//UNIT[i])

    def view(name, args, result):
        rc, calls = h.call(pool, name, *args, reply=words(result))
        assert not calls and not rc["logs"]
        return amount(rc)

    h.check_abi("totalShares", target=pool)
    gas["totalShares"] = view("totalShares", (), shares)
    for name, field in (("reserves", r), ("adminFees", fees)):
        h.check_abi(name, assets[A], target=pool)
        gas[name] = {label: view(name, (assets[i],), field[i])
                     for label, i in zip(STABLE[:3], (A, B, C))}
        h.views([(pool, name, (addr,), 0) for addr in (0, h.owner, 2**160-1)])
    state()
    assert len(gas) == 10 and set(gas) == {sig.split("(")[0] for sig in ABI}
    if extended:
        for method, dx in [("swapBC", SUPPLY-10**12), ("swapAB", 10**22), ("swapCB", 10**9)]:
            swap(method, dx, large=True)
    return gas, failures


def run(folder):
    package = Package(folder)
    assert package.name == "Stable"
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        h = Profile(rpc)
        creation = package.deploy(h)
        gas, failures = history(h, package.addresses)
    print(json.dumps({"deploy": creation, "calls": gas, "reverts": failures}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this benchmark with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?", default=toolchain.ROOT / ".work/LinkedStable")
    toolchain.activate()
    run(parser.parse_args().folder)
