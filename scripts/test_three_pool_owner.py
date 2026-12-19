"""Check live pool ownership through the LP's set_name callback on Cancun Anvil."""
import argparse
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence_replay import THREE, hence
from test_three_pool_empty import check_inputs, deploy_pool
from test_three_pool_limits import curve, toolchain
from test_three_pool_queries import rename, write
from anvil_history import record


def word(x):
    return "0x" + curve.words(x)


def text(data):
    return "0x" + curve.words(32, len(data)) + data.hex().ljust(64, "0")


def history(package):
    with curve.anvil() as node:
        codes, lp, pool = deploy_pool(node, package)
        old, new = node.rpc("eth_accounts")[:2]
        assert old == node.sender and old != new

        def digest(signature):
            return node.rpc("web3_sha3", "0x" + signature.encode().hex())

        methods = {digest(sig)[:10]: sig.split("(")[0] for sig in (
            "totalSupply()", "set_minter(address)", "minter()", "set_name(string,string)",
            "name()", "symbol()", "owner()", "transfer_ownership_deadline()",
            "commit_transfer_ownership(address)", "apply_transfer_ownership()", "revert_transfer_ownership()")}
        selector = {name: key for key, name in methods.items()}
        queue_topic = digest("CommitNewAdmin(uint256,address)")
        owner_topic = digest("NewAdmin(address)")

        def capture():
            return record(node.rpc, tuple(codes), codes, methods)

        # The receipt replay also needs an ordinary visit to each provider image.
        creates, _ = capture()
        node.tx(lp, selector["set_minter"] + curve.words(pool))
        node.tx(creates[0]["to"], selector["totalSupply"])
        node.tx(lp, selector["minter"])
        delay = 3 * 86400
        commit = selector["commit_transfer_ownership"] + curve.words(new)
        apply = selector["apply_transfer_ownership"]
        discarded = []

        def discard(target, data, view, before, after):
            # Preserve the real receipt, including its child trace and logs, but
            # discard the transaction's writes before mining the next request.
            assert node.call(target, view) == before
            snapshot = node.rpc("evm_snapshot")
            node.tx(target, data, seconds=1)
            assert node.call(target, view) == after
            rows, gas = capture()
            discarded.append((len(rows) - 1 + len(discarded), rows[-1], gas[-1]))
            assert node.rpc("evm_revert", snapshot)
            assert node.call(target, view) == before

        node.tx(pool, commit)
        first = node.timestamp + delay
        node.tx(pool, apply, success=False, seconds=delay - 1)
        discard(pool, apply, selector["owner"], word(old), word(new))
        node.tx(pool, selector["owner"])
        node.tx(pool, selector["transfer_ownership_deadline"])
        node.tx(lp, rename(b"before", b"B"))
        node.sender = new
        change = rename(b"after", b"A")
        node.tx(lp, change, success=False)

        # An actual accepted cancellation, distinct from a discarded apply.
        node.sender = old
        node.tx(pool, selector["revert_transfer_ownership"])
        node.tx(pool, selector["transfer_ownership_deadline"])
        node.tx(pool, apply, success=False)
        node.tx(pool, commit)
        second = node.timestamp + delay
        node.tx(pool, apply, seconds=delay)
        node.tx(pool, selector["owner"])
        node.tx(lp, selector["minter"])
        node.tx(lp, change, success=False)
        node.sender = new
        discard(lp, change, selector["name"], text(b"before"), text(b"after"))
        node.tx(lp, selector["name"])
        node.tx(lp, change)
        node.tx(lp, selector["name"])
        node.tx(lp, selector["symbol"])
        rows, gas = capture()

    keeps = [True] * len(rows)
    for index, row, cost in discarded:
        rows.insert(index, row)
        gas.insert(index, cost)
        keeps.insert(index, False)
    calls = rows[len(creates):]

    def visits(method):
        return [r for r in calls if r["method"] == method]

    def results(method):
        return [r["output"] for r in visits(method)]

    assert results("owner") == [word(old), word(new)]
    assert results("transfer_ownership_deadline") == [word(first), word(0)]
    assert results("minter") == [word(pool), word(pool)]
    assert results("name") == [text(b"before"), text(b"after")]
    assert results("symbol") == [text(b"A")]
    for row, deadline in zip(visits("commit_transfer_ownership"), (first, second), strict=True):
        assert row["logs"] == [dict(address=pool, data="0x", topics=[
            queue_topic, word(deadline), word(new)])]
    applies = visits("apply_transfer_ownership")
    assert [r["ok"] for r in applies] == [False, True, False, True]
    for row, deadline in zip(applies[1::2], (first, second), strict=True):
        assert row["timestamp"] == deadline
        assert row["logs"] == [dict(address=pool, data="0x", topics=[owner_topic, word(new)])]
    changes = visits("set_name")
    assert [r["ok"] for r in changes] == [True, False, False, True, True]
    for row, owner in zip(changes, (old, old, new, new, new), strict=True):
        child, = row["children"]
        assert (child["type"], child["from"], child["to"], child["input"]) == (
            "STATICCALL", lp, pool, selector["owner"])
        assert child["output"] == word(owner) and child["error"] is None
        assert row["ok"] == (row["from"] == owner)
    assert all(r["output"] == "0x" and not r["logs"] for r in calls if not r["ok"])
    return creates, calls, gas, keeps[len(creates):]


def test(work, package):
    creates, calls, gas, keeps = history(package)
    report, _, _ = check_inputs(work, package, creates, calls, gas, keeps)
    assert report["probed"]["selected"] and report["lp"]["combined"]["covered"]
    policy = report["lp"]["combined"]["authorization"]
    assert policy["theorem"] == "JournalReplay.QueryWriterHistory"
    assert policy["getter"] == "owner()" and policy["includesDiscarded"]
    dialogues = report["lp"]["dialogues"]
    assert dialogues["includesDiscarded"] and dialogues["count"] == report["lp"]["setName"] == 5

    # Replay the retained chain too. A former owner's once-valid response must
    # be rejected even when only one child output in those receipts is stale.
    retained = [True] * len(creates) + keeps
    rows = [r for r, keep in zip(creates + calls, retained, strict=True) if keep]
    costs = [g for g, keep in zip(gas, retained, strict=True) if keep]
    write(work, rows, costs)
    cmd = ("verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native", "--replay", work)
    replay = hence(work, *cmd)["replay"]
    lp = replay["journals"]["inputs"]["lp"]
    assert lp["combined"]["authorization"] == policy and lp["dialogues"]["count"] == 4
    replies = [r["children"][0] for r in rows if r["method"] == "set_name"]
    assert replies[-1]["output"] != replies[0]["output"]
    replies[-1]["output"] = replies[0]["output"]
    write(work, rows, costs)
    hence(work, *cmd, reject="native_decide")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        test(Path(tmp), args.package.resolve())
    print("Verified LP authorization across ownership changes, cancellation and discards, rejected stale owner")
