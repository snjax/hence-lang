"""Execute the linked ThreePoolViews.hence package on the pinned Cancun node."""
import argparse
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "experiment/curve"), str(ROOT / "bench")]
import bench as curve
import toolchain


def check(folder):
    rule = ROOT / "examples/historical/ThreePoolViews.hence"
    assert (folder / "ThreePool.hence").read_bytes() == rule.read_bytes()
    methods = [m for m in json.loads((folder / "abi.json").read_bytes()) if m["type"] == "function"]
    assert len(methods) == 41
    for m, (name, result) in zip(methods[-3:], [("deadline", "uint256"), ("lp", "address"), ("paused", "bool")]):
        assert m["name"] == name and m["stateMutability"] == "view" and not m["inputs"]
        assert [o["type"] for o in m["outputs"]] == [result]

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


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    check(parser.parse_args().package)
