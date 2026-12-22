"""Compare LP queries to an EOA, the pool, each coin and the LP itself on Cancun Anvil."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from gas_meter import intrinsic
from test_hence_replay import ROOT, THREE, hence
from test_three_pool_limits import curve, hexcode, toolchain
from test_three_pool_queries import rename
from anvil_history import record

METHODS = {"0x06fdde03": "name", "0x07546172": "minter", "0x1652e9fc": "set_minter",
           "0xe1430e06": "set_name"}


def deploy_pool(node, package):
    def images(stem):
        return tuple(hexcode(ROOT / "backend" / f"{stem}.{kind}.hex")
                     for kind in ("creation", "runtime"))

    codes = {f"coin{i}": images("token") for i in range(3)}
    codes["lp"] = images("curve_lp")
    codes["pool"] = tuple(hexcode(package / f"{kind}.hex") for kind in ("creation", "runtime"))

    def deploy(role, args=""):
        return node.deploy("0x" + codes[role][0].hex(), args)

    owner = node.sender
    coins = [deploy(f"coin{i}") for i in range(3)]
    lp = deploy("lp")
    pool = deploy("pool", curve.words(owner, *coins, lp, curve.A, curve.FEE, curve.ADMIN_FEE))
    assert node.rpc("eth_getCode", owner, "latest") == "0x"
    assert node.rpc("eth_getCode", coins[0], "latest") != "0x"
    return codes, lp, pool


def history(package):
    with curve.anvil() as node:
        codes, lp, pool = deploy_pool(node, package)
        owner = node.sender
        change = rename(b"new", b"N")
        node.tx(lp, "0x06fdde03")
        node.tx(lp, change, success=False)  # warm EOA
        node.sender = node.rpc("eth_accounts")[1]
        node.tx(lp, change, success=False)  # same EOA, cold for this sender
        node.sender = owner
        node.tx(lp, change[:10], success=False)  # invalid ABI, no query
        node.tx(lp, "0x06fdde03")
        node.tx(lp, "0x07546172")
        node.tx(lp, "0x1652e9fc" + curve.words(pool))
        node.tx(lp, change)
        node.tx(lp, "0x06fdde03")
        rows, gas = record(node.rpc, tuple(codes), codes, METHODS)
    calls = rows[len(codes):]
    for i, target in ((1, owner), (2, owner), (7, pool)):
        child, = calls[i]["children"]
        assert (child["type"], child["from"], child["to"], child["input"]) == (
            "STATICCALL", lp, target, "0x8da5cb5b")
        assert child["error"] is None
        assert child["output"] == ("0x" if target == owner else "0x" + curve.words(owner))
    assert all(not t["ok"] and t["output"] == "0x" and not t["logs"] for t in calls[1:4])
    assert not calls[3]["children"]
    assert calls[0]["output"] == calls[4]["output"] != calls[8]["output"]
    assert calls[8]["output"] == "0x" + curve.words(32, 3) + b"new".hex().ljust(64, "0")
    assert calls[5]["output"] == "0x" + curve.words(owner)
    assert gas[len(codes)+2] - gas[len(codes)+1] == 2500
    return rows[:len(codes)], calls, gas


def peer_history(package):
    # Journal inputs are frames. Impersonate the current minter only for the
    # next handoff, with zero fees so contract senders need no balance changes.
    with curve.anvil("--auto-impersonate", "--gas-price", "0", "--base-fee", "0",
                     "--disable-min-priority-fee") as node:
        codes, lp, pool = deploy_pool(node, package)
        deployments, _ = record(node.rpc, tuple(codes), codes, METHODS)
        issuers = [t["to"] for t in deployments if t["role"] != "pool"]
        owner = minter = node.sender
        change = rename(b"new", b"N")
        node.tx(lp, "0x06fdde03")
        for target in issuers:
            node.sender = minter
            node.tx(lp, "0x1652e9fc" + curve.words(target))
            node.sender = owner
            assert node.call(lp, "0x07546172") == "0x" + curve.words(target)
            before = node.rpc("eth_getProof", lp, [], "latest")["storageHash"]
            # Reverting attempts have identical effects for both keep values.
            for _ in range(2):
                node.tx(lp, change, success=False)
                assert node.rpc("eth_getProof", lp, [], "latest")["storageHash"] == before
            minter = target
        node.tx(lp, "0x06fdde03")
        rows, gas = record(node.rpc, tuple(codes), codes, METHODS, accounts=(lp, pool))
    calls = rows[len(codes):]
    assert calls[0]["output"] == calls[-1]["output"]
    for i, target in enumerate(issuers):
        start = 1 + 3 * i
        handoff = calls[start]
        assert handoff["ok"] and handoff["from"] == (issuers[i - 1] if i else owner)
        for j in (start + 1, start + 2):
            t = calls[j]
            assert t["input"] == change and not t["ok"] and not t["logs"]
            child, = t["children"]
            assert (child["type"], child["from"], child["to"], child["input"], child["value"]) == (
                "STATICCALL", lp, target, "0x8da5cb5b", 0)
            assert child["error"] == t["error"] == "execution reverted"
            assert child["output"] == t["output"] == "0x"
            assert child["gasUsed"] == 45 and not child["children"]
            base = intrinsic(bytes.fromhex(change[2:]))
            before_query = 2521 if target == lp else 5021  # LP already warm
            available = t["gasLimit"] - base - before_query
            assert child["gas"] == available - available // 64
            assert gas[len(codes) + j] == base + before_query + child["gasUsed"] + 45
    keeps = [True] + [True, True, False] * len(issuers) + [True]
    return rows[:len(codes)], calls, gas, keeps


def check_inputs(work, package, deployments, calls, gas, keeps):
    # Feed Lean only constructor arguments and call inputs. Anvil's receipts
    # and observed child frames stay on this side of the comparison.
    creates = [{k: t[k] for k in ("role", "from", "to", "input", "gasLimit", "timestamp")}
               for t in deployments]
    requests = [{k: t[k] for k in ("from", "to", "input", "timestamp")} | dict(
        frameGas=t["gasLimit"] - intrinsic(bytes.fromhex(t["input"][2:])), keep=keep)
        for t, keep in zip(calls, keeps, strict=True)]
    path = work / "requests.json"

    def check(xs, reject=None):
        path.write_text(json.dumps(dict(deployments=creates, requests=xs)))
        return hence(work, "verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native",
                   "--requests", path, reject=reject)

    delivery = check(requests)
    scenario = delivery["scenario"]
    assert scenario["certificateSHA256"] == delivery["trust"]["sourceProofSHA256"]
    report = scenario["journals"]["inputs"]
    assert report["sha256"] == sha256(path.read_bytes()).hexdigest()
    assert report["execution"]["deployGas"] == gas[:len(creates)]
    assert report["execution"]["calls"] == [
        dict(status="returned" if t["ok"] else "reverted", output=t["output"], keep=keep,
             children=len(t["children"]), logs=len(t["logs"]), gasUsed=cost)
        for t, cost, keep in zip(calls, gas[len(creates):], keeps, strict=True)]
    return report, requests, check


def test(work, package):
    deployments, calls, gas = history(package)
    report, requests, check = check_inputs(work, package, deployments, calls, gas, [True] * len(calls))
    lp = report["lp"]
    assert lp["combined"]["covered"] and lp["setName"] == 4
    dialogues = lp["dialogues"]
    assert dialogues["theorem"] == "JournalReplay.Dialogues"
    assert set(dialogues["noCodeChecks"]) == {"empty runtime", "ordinary address", "empty response", "caller rollback"}
    assert (dialogues["noCode"], dialogues["count"], dialogues["rejectedBeforeQuery"]) == (2, 1, 1)

    # A precompile is not an empty issuer, even if eth_getCode returns 0x.
    handoff = requests[6] | {"input": "0x1652e9fc" + curve.words(1)}
    check([handoff, requests[7]], reject=f"Unsupported request index 1 (zero-based), target {requests[7]['to']}, "
          f"selector 0xe1430e06, LP issuer 0x{1:040x}.")

    report, _, _ = check_inputs(work, package, *peer_history(package))
    lp = report["lp"]
    assert lp["combined"]["covered"] and lp["setName"] == 8
    d = lp["dialogues"]
    assert (d["deniedPeer"], d["deniedSelf"], d["noCode"], d["count"], d["rejectedBeforeQuery"]) == (8, 2, 0, 0, 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        test(Path(tmp), args.package.resolve())
    print("Verified LP issuer queries to an EOA, pool, coins and self, and rejected a precompile")
