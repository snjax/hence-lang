"""Execute linked ThreePool view, fee, unit and proposal examples on the pinned Cancun node."""
import argparse
from contextlib import contextmanager
from itertools import permutations
import json
import os
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "experiment/curve"), str(ROOT / "bench")]
import bench as curve
import toolchain


@contextmanager
def deployed(folder):
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with curve.anvil() as node:
        curve.keccak256 = lambda b: bytes.fromhex(node.rpc("web3_sha3", "0x" + b.hex())[2:])

        def deploy(name, args=""):
            prefix = name + "." if name else ""
            creation = ROOT / "backend" if name else folder
            code = (creation / (prefix + "creation.hex")).read_text().strip()
            addr = node.deploy("0x" + code.removeprefix("0x"), args)
            runtime = (folder / (prefix + "runtime.hex")).read_text().strip()
            assert node.rpc("eth_getCode", addr, "latest") == "0x" + runtime.removeprefix("0x")
            return addr

        coins = [deploy("token") for _ in range(3)]
        lp = deploy("curve_lp")
        pool = deploy("", curve.words(node.sender, *coins, lp, curve.A, curve.FEE, curve.ADMIN_FEE))
        yield node, pool, lp


def methods_for(folder, example):
    rule = ROOT / "examples/historical" / example
    assert (folder / "ThreePool.hence").read_bytes() == rule.read_bytes()
    return [m for m in json.loads((folder / "abi.json").read_bytes()) if m["type"] == "function"]


def check(folder):
    methods = methods_for(folder, "ThreePoolViews.hence")
    assert len(methods) == 41
    for m, (name, result) in zip(methods[-3:], [("deadline", "uint256"), ("lp", "address"), ("paused", "bool")]):
        assert m["name"] == name and m["stateMutability"] == "view" and not m["inputs"]
        assert [o["type"] for o in m["outputs"]] == [result]
    with deployed(folder) as (node, pool, lp):
        deadline = node.timestamp + 60 * 86400
        for transition, paused in ((None, 0), ("kill_me()", 1), ("unkill_me()", 0)):
            if transition:
                node.tx(pool, curve.data(transition))
            for name, result in (("deadline", deadline), ("lp", int(lp, 16)), ("paused", paused)):
                request = curve.data(name + "()")
                for suffix in ("", "ff", "0a" * 65):
                    assert node.call(pool, request + suffix) == curve.hexword(result)
                assert node.call(pool, request[:-2]) == {"revert": "0x"}
        print("Checked deployed LP, deadline and pause state across two transitions and 36 calls")


def proposals(folder):
    assert len(methods_for(folder, "ThreePoolPolicy.hence")) == 38
    fee, admin, delay = 3000000, 7000000000, 2 * 86400
    with deployed(folder) as (node, pool, _):
        def read(name):
            return node.read(pool, name + "()")

        queue = "commit_new_fee(uint256,uint256)"
        for amounts in ((fee + 1, 0), (0, admin + 1)):
            node.tx(pool, curve.data(queue, *amounts), success=False)
            assert read("admin_actions_deadline") == read("future_fee") == read("future_admin_fee") == 0
        node.tx(pool, curve.data(queue, fee, admin))
        deadline = node.timestamp + delay
        assert read("admin_actions_deadline") == deadline
        node.tx(pool, curve.data("apply_new_fee()"), success=False, seconds=delay - 1)
        assert read("admin_actions_deadline") == deadline
        assert (read("fee"), read("admin_fee")) == (curve.FEE, curve.ADMIN_FEE)
        assert (read("future_fee"), read("future_admin_fee")) == (fee, admin)
        node.tx(pool, curve.data("apply_new_fee()"), seconds=1)
        assert read("admin_actions_deadline") == 0
        assert (read("fee"), read("admin_fee")) == (fee, admin)
        other = node.rpc("eth_accounts")[1]
        node.tx(pool, curve.data("commit_transfer_ownership(address)", other))
        deadline = node.timestamp + delay
        assert read("transfer_ownership_deadline") == deadline
        node.tx(pool, curve.data("apply_transfer_ownership()"), success=False, seconds=delay - 1)
        assert read("transfer_ownership_deadline") == deadline
        assert (read("owner"), read("future_owner")) == (int(node.sender, 16), int(other, 16))
        node.tx(pool, curve.data("apply_transfer_ownership()"), seconds=1)
        assert read("transfer_ownership_deadline") == 0
        assert read("owner") == int(other, 16)
        print("Checked both fee caps and both proposal delays at their exact Cancun boundaries")


def actions(folder, history=None):
    # The 38-method reference supplies transaction inputs and independent
    # expected statuses. Re-execute every call against the new deployment.
    reference = ROOT / "bench/results/three_pool/history.jsonl"
    baseline = [json.loads(line) for line in reference.read_text().splitlines()]
    methods = methods_for(folder, "ThreePoolActions.hence")
    assert len(methods) == 41
    assert [m["name"] for m in methods[-3:]] == ["postpone_fee", "defer_owner", "deadline"]
    for method in methods[-3:-1]:
        assert method["stateMutability"] == "nonpayable" and not method["outputs"]
        assert [arg["type"] for arg in method["inputs"]] == ["uint256"]
    view = methods[-1]
    assert view["stateMutability"] == "view" and not view["inputs"]
    assert [o["type"] for o in view["outputs"]] == ["uint256"]
    abi = json.loads((folder / "abi.json").read_bytes())
    event, = [e for e in abi if e["type"] == "event" and e["name"] == "FeePostponed"]
    assert not event["anonymous"]
    assert [(a["type"], a["indexed"]) for a in event["inputs"]] == [("uint256", True), ("uint256", False)]
    rows = {t["input"][:10]: t["method"] for t in baseline[5:]}
    with deployed(folder) as (node, pool, _):
        assert [t["type"] for t in baseline[:5]] == ["CREATE"] * 5 and baseline[4]["to"] == pool
        fee, owner = "postpone_fee(uint256)", "defer_owner(uint256)"
        read_fee, read_owner = "admin_actions_deadline()", "transfer_ownership_deadline()"
        other = node.rpc("eth_accounts")[1]
        topic = "0x" + curve.keccak256(b"FeePostponed(uint256,uint256)").hex()
        for sig in (fee, owner, "deadline()"):
            rows[curve.data(sig)] = sig.split("(")[0]

        def snapshot():
            return node.rpc("eth_getProof", pool, [], "latest")["storageHash"]

        def rejected(sig, amount, foreign=False):
            before = snapshot()
            with patch.object(node, "sender", other if foreign else node.sender):
                receipt = node.tx(pool, curve.data(sig, amount), success=False, seconds=1)
            assert not receipt["logs"] and snapshot() == before

        def extend(sig, getter, value):
            start = node.read(pool, getter)
            assert start > 0
            rejected(sig, value, foreign=True)
            rejected(sig, 0)
            rejected(sig, curve.MAX + 1 - start if sig == fee else 86401)
            receipt = node.tx(pool, curve.data(sig, value) + "feed", seconds=1)
            assert node.read(pool, getter) == start + value
            if sig == fee:
                log, = receipt["logs"]
                assert log["address"] == pool and log["topics"] == [topic, curve.hexword(start + value)]
                assert log["data"] == curve.hexword(value)
            else:
                assert not receipt["logs"]
            return start + value

        shifts = 0
        for t in baseline[5:]:
            assert t["from"] == node.sender and t["value"] == 0
            name = t["method"]
            when = t["timestamp"] + shifts
            if name == "commit_new_fee" and not shifts:
                rejected(fee, 1)
            if name in ("apply_new_fee", "apply_transfer_ownership"):
                is_fee = name == "apply_new_fee"
                method, getter = (fee, read_fee) if is_fee else (owner, read_owner)
                delta = 43200 if is_fee else 86400
                assert node.read(pool, getter) == when
                deadline = extend(method, getter, delta)
                assert node.read(pool, read_owner if is_fee else read_fee) == 0
                node.tx(pool, t["input"], success=False, seconds=when - node.timestamp)
                assert node.read(pool, getter) == deadline
                shifts += delta
                when = deadline
            assert when > node.timestamp
            node.tx(t["to"], t["input"], success=t["ok"], seconds=when - node.timestamp)
            if name == "apply_new_fee":
                assert node.read(pool, read_fee) == 0 and node.read(pool, "fee()") == 3000000
            if name == "apply_transfer_ownership":
                assert node.read(pool, read_owner) == 0 and node.read(pool, "owner()") == int(other, 16)
        assert node.read(pool, "deadline()") == baseline[4]["timestamp"] + 60 * 86400
        node.tx(pool, curve.data("deadline()"))
        rejected(owner, 1, foreign=True)
        if history:
            save_history(node, folder, history, rows)
        print("Checked both deadlines, fee log, rollback and activation for the 41-method pool")


def save_history(node, folder, out, selectors=None, *, imbalance=False):
    from anvil_history import record, serialize
    from three_pool_history import artifacts, ROLES, INDICES

    images, _ = artifacts(folder)
    codes = {role: images[i] for role, i in zip(ROLES, INDICES, strict=True)}
    signatures = [
        "set_minter(address)", "approve(address,uint256)", "add_liquidity(uint256[3],uint256)",
        "commit_new_fee(uint256,uint256)", "exchange(int128,int128,uint256,uint256)",
        "remove_liquidity_one_coin(uint256,int128,uint256)", "get_dy(int128,int128,uint256)",
        "get_dy_underlying(int128,int128,uint256)", "calc_withdraw_one_coin(uint256,int128)",
        "remove_liquidity_imbalance(uint256[3],uint256)",
    ]
    methods = {curve.data(sig): sig.split("(")[0] for sig in signatures}
    rows, gas = record(node.rpc, ROLES, codes, selectors or methods)
    counts = (len(rows), sum(not r["ok"] for r in rows))
    assert counts == ((78, 15) if selectors is not None else (41 + 2 * imbalance, 7)), counts
    out.mkdir(parents=True)
    for name, content in serialize(rows, gas, "ThreePool").items():
        (out / name).write_text(content)
    print(f"Saved {len(rows)} transactions and {sum(gas)} gas for --replay {out}")


def charges(folder, history=None):
    trades(folder, "ThreePoolCharge.hence", 2, history)


def liquidity_fees(node, pool, coins, lp, divisor):
    """A noninitial deposit and imbalance burn both charge fees in native coin units."""
    def liquidity(balances):
        return curve.invariant([x * (10**18 // u) for x, u in zip(balances, curve.UNIT)], curve.A)

    def charge(amount, rate):
        return -(-amount * rate // (10**10 * divisor))

    amounts = [10**18 + 503, 0, 123456]
    for method, sign, limit in (("add_liquidity", 1, 0), ("remove_liquidity_imbalance", -1, curve.MAX)):
        state = curve.observe(node, pool, coins, lp)
        balances = state["reserves"]
        adjusted = [x + sign * y for x, y in zip(balances, amounts)]
        d0, d1 = liquidity(balances), liquidity(adjusted)
        rate = curve.FEE * 3 // 8
        fees = [charge(abs(x * d1 // d0 - y), rate) for x, y in zip(balances, adjusted)]
        admin = [charge(f, curve.ADMIN_FEE) for f in fees]
        priced = liquidity([x - f for x, f in zip(adjusted, fees)])
        supply = state["lpSupply"]
        # The pool burns one extra share on an imbalanced exit.
        shares = abs(priced - d0) * supply // d0 + int(sign < 0)
        total = supply + sign * shares
        receipt = node.tx(pool, curve.data(method + "(uint256[3],uint256)", *amounts, limit))
        event = receipt["logs"][-1]
        assert event["address"] == pool and event["data"] == "0x" + curve.words(*amounts, *fees, d1, total)
        after = curve.observe(node, pool, coins, lp)
        assert after["reserves"] == [x - f for x, f in zip(adjusted, admin)]
        assert after["lpSupply"] == total


def ceiling(folder, history=None):
    trades(folder, "ThreePoolCeil.hence", 2, history, round_up=True)


def units(folder, history=None):
    with patch.object(curve, "UNIT", [10**18, 10**8, 10**8]):
        trades(folder, "ThreePoolUnits.hence", 1, history)


def output(folder, history=None):
    # Subtract one basis point rounded upwards. Independent of the chosen
    # checked intermediates in the DSL, including its addition boundary.
    trades(folder, "ThreePoolOutput.hence", 1, history, deduction=lambda n: -(-n // 10000))


def trades(folder, example, divisor, history, *, deduction=None, round_up=False):
    assert len(methods_for(folder, example)) == 38
    with deployed(folder) as (node, pool, lp):
        coins = [f"0x{node.read(pool, 'coins(uint256)', i):040x}" for i in range(3)]
        node.tx(lp, curve.data("set_minter(address)", pool))
        # The proposal cap keeps its original numerator, even though it used
        # to coincide with the denominator. Changing both would miss this test.
        node.tx(pool, curve.data("commit_new_fee(uint256,uint256)", 0, 10**10 + 1), success=False)
        for coin in coins:
            node.tx(coin, curve.data("approve(address,uint256)", pool, curve.MAX))
        amounts = [500_000 * unit for unit in curve.UNIT]
        node.tx(pool, curve.data("add_liquidity(uint256[3],uint256)", *amounts, 0))
        state = curve.observe(node, pool, coins, lp)
        # Exact change of units for the independent reference with divisor 10^10.
        assert state["lpSupply"] == state["lpBalance"] == 1_500_000 * 10**18
        assert node.read(pool, "get_virtual_price()") == 10**18
        assert curve.FEE % divisor == curve.ADMIN_FEE % divisor == 0
        changed = set()
        for i, j in permutations(range(3), 2):
            dx = 1000 * curve.UNIT[i] + 11
            args = (state["reserves"], curve.A, curve.FEE // divisor,
                    curve.ADMIN_FEE // divisor, i, j, dx)
            expected = curve.quote(*args)
            if round_up:
                baseline = expected
                expected = curve.quote(*args, round_up=True)
                changed.update(k for k in expected if expected[k] != baseline[k])
            if deduction is not None:
                baseline = expected
                expected = curve.quote(*args, deduction=deduction)
                for key in ("exchange", "quote"):
                    assert 0 < expected[key] < baseline[key]
            for name in ("get_dy", "get_dy_underlying"):
                sig = name + "(int128,int128,uint256)"
                assert node.read(pool, sig, i, j, dx) == expected["quote"]
                if history:
                    node.tx(pool, curve.data(sig, i, j, dx))
            swap = "exchange(int128,int128,uint256,uint256)"
            dy = expected["exchange"]
            node.tx(pool, curve.data(swap, i, j, dx, dy + 1), success=False)
            assert state == curve.observe(node, pool, coins, lp)
            # A permissive minimum exposes an independently mis-scaled payment
            # even if the quote and the slippage-rejection test both passed.
            minimum = 1 if example == "ThreePoolUnits.hence" else dy
            node.tx(pool, curve.data(swap, i, j, dx, minimum))
            after = curve.observe(node, pool, coins, lp)
            delta = [0, 0, 0]
            delta[i], delta[j] = dx, -dy
            for k, change in enumerate(delta):
                assert after["wallet"][k] == state["wallet"][k] - change
                assert after["inPool"][k] == state["inPool"][k] + change
                admin = expected["admin"] if k == j else 0
                assert after["reserves"][k] == state["reserves"][k] + change - admin
            assert node.read(pool, "admin_balances(uint256)", j) == after["inPool"][j] - after["reserves"][j]
            state = after
        if round_up:
            assert changed == {"quote", "exchange", "admin"}, changed
        for j in range(3):
            sig = "calc_withdraw_one_coin(uint256,int128)"
            out = node.read(pool, sig, 10**18, j)
            if history:
                node.tx(pool, curve.data(sig, 10**18, j))
            node.tx(pool, curve.data("remove_liquidity_one_coin(uint256,int128,uint256)", 10**18, j, out))
            after = curve.observe(node, pool, coins, lp)
            assert after["wallet"][j] - state["wallet"][j] == out > 0
            assert after["lpSupply"] == state["lpSupply"] - 10**18
            state = after
        if round_up:
            liquidity_fees(node, pool, coins, lp, divisor)
            print("Checked rounded LP charges, admin accrual, events and supply on deposit and imbalance burn")
        if history:
            save_history(node, folder, history, imbalance=round_up)
        print("Checked both quotes, transfers, admin fees and rollback in six directions and three exits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--policy", dest="run", action="store_const", const=proposals)
    modes.add_argument("--charge", dest="run", action="store_const", const=charges)
    modes.add_argument("--ceil", dest="run", action="store_const", const=ceiling)
    modes.add_argument("--output", dest="run", action="store_const", const=output)
    modes.add_argument("--units", dest="run", action="store_const", const=units)
    modes.add_argument("--actions", dest="run", action="store_const", const=actions)
    parser.set_defaults(run=check)
    parser.add_argument("--history", type=Path, help="save a fresh --actions, --charge, --ceil, --output or --units workload for --replay")
    options = parser.parse_args()
    if options.history:
        if options.run not in (charges, ceiling, output, units, actions):
            parser.error("--history requires --actions, --charge, --ceil, --output or --units")
        options.run(options.package, options.history)
    else:
        options.run(options.package)
