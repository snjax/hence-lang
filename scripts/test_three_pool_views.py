"""Execute linked ThreePool view, fee and proposal examples on the pinned Cancun node."""
import argparse
from contextlib import contextmanager
from itertools import permutations
import json
import os
from pathlib import Path
import sys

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


def charges(folder):
    assert len(methods_for(folder, "ThreePoolCharge.hence")) == 38
    with deployed(folder) as (node, pool, lp):
        # The proposal cap keeps its original numerator, even though it used
        # to coincide with the denominator. Changing both would miss this test.
        node.tx(pool, curve.data("commit_new_fee(uint256,uint256)", 0, 10**10 + 1), success=False)
        coins = [f"0x{node.read(pool, 'coins(uint256)', i):040x}" for i in range(3)]
        node.tx(lp, curve.data("set_minter(address)", pool))
        for coin in coins:
            node.tx(coin, curve.data("approve(address,uint256)", pool, curve.MAX))
        amounts = [500_000 * unit for unit in curve.UNIT]
        node.tx(pool, curve.data("add_liquidity(uint256[3],uint256)", *amounts, 0))
        state = curve.observe(node, pool, coins, lp)
        # Exact change of units for the independent reference with divisor 10^10.
        assert curve.FEE % 2 == curve.ADMIN_FEE % 2 == 0
        for i, j in permutations(range(3), 2):
            dx = 1000 * curve.UNIT[i] + 11
            expected = curve.quote(state["reserves"], curve.A, curve.FEE // 2,
                                   curve.ADMIN_FEE // 2, i, j, dx)
            for name in ("get_dy", "get_dy_underlying"):
                assert node.read(pool, name + "(int128,int128,uint256)", i, j, dx) == expected["quote"]
            swap = "exchange(int128,int128,uint256,uint256)"
            dy = expected["exchange"]
            node.tx(pool, curve.data(swap, i, j, dx, dy + 1), success=False)
            assert state == curve.observe(node, pool, coins, lp)
            node.tx(pool, curve.data(swap, i, j, dx, dy))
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
        print("Checked the proposal cap, both quotes, payment, reserves, admin fees and rollback in six directions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--policy", dest="run", action="store_const", const=proposals)
    modes.add_argument("--charge", dest="run", action="store_const", const=charges)
    parser.set_defaults(run=check)
    options = parser.parse_args()
    options.run(options.package)
