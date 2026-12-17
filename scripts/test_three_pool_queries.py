"""Regenerate a short ThreePool history on Cancun Anvil and verify the LP's static queries."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fem_replay import POOL, ROOT, THREE, fem
from test_three_pool_limits import curve
from anvil_history import record, serialize
from fixed_project_history import read as read_history
from verify_three_pool import LABEL, PROVIDERS, ROLES, receipts


def rename(title, ticker):
    def payload(data):
        return f"{len(data):064x}" + data.hex().ljust(64 * ((len(data) + 31) // 32), "0")
    first = payload(title)
    return f"0xe1430e06{64:064x}{64+len(first)//2:064x}" + first + payload(ticker)


def history(package):
    def read(file):
        return bytes.fromhex(file.read_text().strip().removeprefix("0x"))

    def code(stem):
        return tuple(read(ROOT / "backend" / f"{stem}.{part}.hex") for part in ("creation", "runtime"))

    codes = {f"coin{i}": code("token") for i in range(3)}
    codes["lp"] = code("curve_lp")
    codes["pool"] = read(package / "creation.hex"), read(package / "runtime.hex")
    methods = {"0xe1430e06": "set_name", "0x06fdde03": "name", "0x95d89b41": "symbol"}
    with curve.anvil() as node:
        # Reuse the four provider creations, pool constructor, handoff and approvals.
        for line in (POOL / "history.jsonl").read_text().splitlines()[:9]:
            t = json.loads(line)
            assert node.sender == t["from"]
            if t["type"] == "CREATE":
                init = "0x" + codes[t["role"]][0].hex() + t["input"][2:]
                assert node.tx(None, init)["contractAddress"] == t["to"]
                if t["role"] == "lp":
                    lp = t["to"]
            else:
                node.tx(t["to"], t["input"])
                methods[t["input"][:10]] = t["method"]
        node.tx(lp, rename(b"x" * 63, b"long"))
        owner = node.sender
        node.sender = node.rpc("eth_accounts")[1]
        node.tx(lp, rename(b"bad", b"bad"), success=False)
        node.sender = owner
        node.tx(lp, "0x06fdde03")
        node.tx(lp, rename(b"short", b"ok"))
        node.tx(lp, "0x06fdde03")
        node.tx(lp, "0x95d89b41")
        rows, gas = record(node.rpc, tuple(codes), codes, methods)
    assert [r["ok"] for r in rows if r["method"] == "set_name"] == [True, False, True]
    assert all(r["children"][0]["type"] == "STATICCALL" for r in rows if r["method"] == "set_name")
    return rows, gas


def write(work, rows, gas):
    for name, value in serialize(rows, gas, LABEL).items():
        (work / name).write_text(value)


def test(work, package):
    rows, gas = history(package)
    write(work, rows, gas)
    try:
        read_history(work / "history.jsonl", "pool", ROLES, PROVIDERS)
    except ValueError as err:
        assert "expected a direct call" in str(err)
    else:
        raise AssertionError("ordinary project profile accepted callbacks")
    cmd = ("verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native", "--replay", work)
    replay = fem(work, *cmd)["replay"]
    lp = replay["lpModel"]
    assert replay["journals"]["queries"] == dict(
        theorem="ProjectReplay.QueriesFromActivation", provider="lp", selectors="all", scan="Query.only",
        scope="every direct LP call after any admitted prefix",
        result=["Gate.Intact", "readOnly subtree", "pool StrictStep"], includesReverts=True, model="pool")
    mixed = replay["activation"]["interleaved"]
    assert lp["methods"] == 14 and lp["queries"]["visits"] == 3 and lp["excluded"] == []
    assert mixed["lp"] == "ABI selectors except set_name"
    assert mixed["lpAccounting"]["writable"]["sampledVisits"] == 4
    child, = rows[9]["children"]
    child["type"] = "CALL"
    write(work, rows, gas)
    try:
        receipts(work)
    except ValueError as err:
        assert "expected isolated static query" in str(err)
    else:
        raise AssertionError("accepted a mutable callback")
    assert int(child["output"], 16) == int(rows[9]["from"], 16)
    child.update(type="STATICCALL", output="0x" + "00" * 32)
    write(work, rows, gas)
    fem(work, *cmd, reject="native_decide")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        test(Path(tmp), args.package.resolve())
    print("Verified LP queries and rejected a mutable call and a forged owner reply")
