"""Verify LP static queries and the pool frame budgets against a fresh Cancun history."""
import argparse
from hashlib import sha256
import subprocess
import sys
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from test_hence_replay import POOL, ROOT, THREE, hence
from test_three_pool_limits import curve, toolchain
from anvil_history import record, serialize
from fixed_project_history import read as read_history
from verify_three_pool import (FILES, LABEL, PROVIDERS, ROLES, check_frame_coverage, frame_prices,
                               receipts, read_requests)


def rename(title, ticker):
    def payload(data):
        return f"{len(data):064x}" + data.hex().ljust(64 * ((len(data) + 31) // 32), "0")
    first = payload(title)
    return f"0xe1430e06{64:064x}{64+len(first)//2:064x}" + first + payload(ticker)


def shared(data):
    # One unaligned slice for both strings, without the right padding.
    return f"0xe1430e06{65:064x}{65:064x}ff{len(data):064x}" + data.hex()


def invalid():
    raw = shared(b"abc")
    return [raw[:10], raw[:10+126], raw[:-2],
            raw[:10] + f"{2**256-32:064x}" + raw[74:],
            raw[:74] + f"{2**64:064x}" + raw[138:],
            rename(b"x" * 65, b"a"), rename(b"z", b"x" * 33)]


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
        node.tx(lp, shared(b"a\x00\xff"))
        node.tx(lp, "0x06fdde03")
        node.tx(lp, "0x95d89b41")
        node.tx(lp, rename(b"abc", b"xyz")[:-58] + "ff"*30)
        node.tx(lp, "0x95d89b41")
        for data in invalid():
            node.tx(lp, data, success=False)
        node.tx(lp, "0x06fdde03")
        rows, gas = record(node.rpc, tuple(codes), codes, methods)
    good = rows[:-len(invalid())-1]
    assert [r["ok"] for r in good if r["method"] == "set_name"] == [True, False, True, True, True]
    for row in rows[len(good):-1]:
        assert not row["ok"] and not row["children"] and not row["logs"] and row["output"] == "0x"
    assert rows[-1]["output"] == f"0x{32:064x}{3:064x}" + b"abc".hex().ljust(64, "0")
    for row, data in zip((good[-4], good[-3], good[-1]), [b"a\x00\xff", b"a\x00\xff", b"xyz"]):
        assert row["output"] == f"0x{32:064x}{len(data):064x}" + data.hex().ljust(64, "0")
    assert all(r["children"][0]["type"] == "STATICCALL" for r in good if r["method"] == "set_name")
    return rows, gas


def write(work, rows, gas):
    for name, value in serialize(rows, gas, LABEL).items():
        (work / name).write_text(value)


def pool_requests(rows):
    create = {t["role"]: t for t in rows if t["type"] == "CREATE"}
    pool = create["pool"]["to"]
    owner = create["pool"]["from"]

    def call(data, budget, keep=True, to=pool):
        return {"input": data, "frameGas": budget, "keep": keep, "to": to,
                "timestamp": rows[-1]["timestamp"], "from": owner}

    return create, pool, call


def share_requests(rows):
    """Discard the first mint, then keep it and price the same LP supply three ways."""
    create, pool, call = pool_requests(rows)
    approval = f"0x095ea7b3{int(pool, 16):064x}{2**256-1:064x}"
    approve = [call(approval, 100000, to=create[f"coin{i}"]["to"]) for i in range(3)]
    add = call(f"0x4515cef3{10**21:064x}{10**9:064x}{10**9:064x}{0:064x}", 2791432)
    view = call("0xbb7b8b80", 271948)
    estimate = call(f"0x3883e119{10**18:064x}{10**6:064x}{10**6:064x}{1:064x}", 447779)
    single = call(f"0xcc2b27d7{10**18:064x}{0:064x}", 445477)
    return approve + [add | {"keep": False}, view, add, view, estimate, single]


def check_share_reads(extra, calls):
    prices = extra["lpReads"]
    assert prices["theorem"] == "JournalReplay.Participants.LeafAfter"
    assert prices["rule"] == "JournalReplay.Participants.NextLeaf"
    supply = ["totalSupply()"]
    assert prices["rows"] == [
        dict(signature="get_virtual_price()", reads=supply, body=271730, frame=271948),
        dict(signature="calc_token_amount(uint256[3],bool)", reads=supply, body=447550, frame=447779),
        dict(signature="calc_withdraw_one_coin(uint256,int128)", reads=supply, body=445248, frame=445477)]
    assert [t["children"] for t in calls] == [0, 0, 0, 7, 1, 7, 1, 1, 1]
    assert [t["keep"] for t in calls] == [True] * 3 + [False] + [True] * 5
    assert [t["status"] for t in calls] == ["returned"] * 4 + ["reverted"] + ["returned"] * 4
    assert calls[3]["output"] == calls[4]["output"] == calls[5]["output"] == "0x"
    # Confirmed independently by replay on Cancun Anvil with the same frame limits.
    assert [int(t["output"], 16) for t in calls[-3:]] == [10**18, 3 * 10**18, 999799833399041497]


def move_requests(rows):
    """Trade before collecting admin fees, then exercise all three withdrawal paths."""
    _, _, call = pool_requests(rows)
    exchange = call(f"0x3df02124{0:064x}{1:064x}{10**18:064x}{0:064x}", 427147)
    withdraw = call("0x30c54085", 153289)
    remove = call(f"0xecb586a5{10**18:064x}{0:0192x}", 488022)
    imbalance = call(f"0x9fdaea0c{10**18:064x}{0:0128x}{10**20:064x}", 1035415)
    single = call(f"0x1a4d01d2{10**18:064x}{0:0128x}", 637934)
    return [exchange, withdraw, remove, imbalance, single]


def check_move_frames(extra, calls):
    prices = extra["moveFrames"]
    assert prices["theorem"] == "ThreePool.MoveFrames.After"
    assert prices["rule"] == "ThreePool.MoveFrames.afterPrefix"
    assert prices["rows"] == [
        dict(signature="withdraw_admin_fees()", body=152966, frame=153289),
        dict(signature="exchange(int128,int128,uint256,uint256)", body=426813, frame=427147),
        dict(signature="add_liquidity(uint256[3],uint256)", body=2791120, frame=2791432),
        dict(signature="remove_liquidity(uint256,uint256[3])", body=487710, frame=488022),
        dict(signature="remove_liquidity_imbalance(uint256[3],uint256)", body=1035081, frame=1035415),
        dict(signature="remove_liquidity_one_coin(uint256,int128,uint256)", body=637622, frame=637934)]
    # The mint and its discarded twin are checked in check_share_reads.
    assert all(t["status"] == "returned" and t["output"] == "0x" and t["keep"] for t in calls)
    assert [t["children"] for t in calls] == [2, 4, 5, 3, 3]
    assert [t["logs"] for t in calls] == [3, 1, 5, 3, 3]


def reject_invalid_tables(extra, abi):
    from types import SimpleNamespace
    from unittest import TestCase

    rows = extra["moveFrames"]["rows"]
    marker = "HENCE_MOVE_PRICES "
    reject = TestCase().assertRaises
    expected = marker + json.dumps(rows)
    assert frame_prices(expected, marker, mode=None) == rows
    for damaged in (rows + rows[:1], [rows[0] | {"body": True}], [rows[0] | {"write": True}],
                    [rows[0] | {"frame": rows[0]["body"] - 1}]):
        with reject(ValueError):
            frame_prices(marker + json.dumps(damaged), marker, mode=None)
    for report in ("", expected + "\n" + expected):
        with reject(ValueError):
            frame_prices(report, marker, mode=None)
    tables = SimpleNamespace(local_prices=extra["localFrames"]["rows"], read_prices=extra["coinReads"]["rows"],
                             lp_prices=extra["lpReads"]["rows"], move_prices=rows)
    check_frame_coverage(tables, abi)
    for damaged in (rows[1:], [rows[0] | {"signature": tables.read_prices[0]["signature"]}] + rows[1:]):
        with reject(ValueError):
            tables.move_prices = damaged
            check_frame_coverage(tables, abi)


def local_requests(rows):
    """Read A and check that only a retained ownership proposal changes the candidate."""
    _, _, call = pool_requests(rows)
    propose = call(f"0x6b441a40{150:064x}", 50451)
    candidate = call("0x1ec0cdc1", 2346)
    return [call("0xf446c1d0", 8827), propose | {"keep": False}, candidate,
            propose, candidate, propose, call("0x86fbf193", 24687), call("0xe0a0b586", 2324)]


def check_local_frames(extra, calls):
    prices = extra["localFrames"]
    assert prices["theorem"] == "JournalReplay.Participants.LocalAfter"
    assert prices["rule"] == "JournalReplay.Participants.NextLocal"
    assert not any("successful" in premise or "at least" in premise for premise in prices["requires"])
    assert prices["gas"]["externalCalls"] is False
    assert prices["gas"]["threshold"] == "at most the listed frame gas"
    assert "revert" in prices["gas"]["funded"] and "exception" in prices["gas"]["below"]
    rows = {b["signature"]: (b["frame"], b["write"]) for b in prices["rows"]}
    assert len(rows) == 27 and sum(write for _, write in rows.values()) == 10
    assert rows["A()"] == (8827, False)
    assert rows["future_owner()"] == (2346, False)
    assert rows["commit_transfer_ownership(address)"] == (50451, True)
    assert rows["revert_transfer_ownership()"] == (24687, True)
    assert rows["transfer_ownership_deadline()"] == (2324, False)
    assert not any(t["children"] for t in calls)
    assert [t["keep"] for t in calls] == [True, False] + [True] * 6
    assert [t["status"] for t in calls] == ["returned"] * 5 + ["reverted"] + ["returned"] * 2
    assert [int(calls[i]["output"], 16) for i in (0, 2, 4, 7)] == [2000, 0, 150, 0]


def coin_requests(rows):
    """Spend a new surplus twice, discarding the first donation."""
    create, pool, call = pool_requests(rows)
    pay = call(f"0xa9059cbb{int(pool, 16):064x}{37:064x}", 100000, to=create["coin0"]["to"])
    read = call(f"0xe2e7d264{0:064x}", 9505)
    donate = call("0x524c3901", 90134)
    return [pay, read, donate | {"keep": False}, read, donate, read]


def check_coin_reads(extra, calls):
    prices = extra["coinReads"]
    assert prices["theorem"] == "JournalReplay.Participants.ReadAfter"
    assert prices["rule"] == "JournalReplay.Participants.NextRead"
    balance = ["balanceOf(address)"]
    assert prices["rows"] == [
        dict(signature="admin_balances(uint256)", reads=balance, body=9298, frame=9505),
        dict(signature="donate_admin_fees()", reads=balance * 3, body=89833, frame=90134)]
    assert all(t["status"] == "returned" for t in calls)
    assert [t["children"] for t in calls] == [0, 1, 3, 1, 3, 1]
    assert [t["keep"] for t in calls] == [True, True, False, True, True, True]
    assert [int(t["output"], 16) for t in calls[1::2]] == [37, 37, 0]
    assert calls[2]["output"] == calls[4]["output"] == "0x"


def inputs(work, package, rows):
    """No receipts after activation. Discard one successful write and read again."""
    def call(i, data=None, keep=True):
        row = rows[i]
        return {"from": row["from"], "to": row["to"], "timestamp": row["timestamp"],
                "input": data or row["input"], "frameGas": 400000, "keep": keep}

    path = work / "requests.json"
    for change in ({"output": "0x"}, {"children": []}, {"frameGas": True}, {"keep": 1}):
        path.write_text(json.dumps([call(5) | change]))
        try:
            read_requests(path)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {change}")
    # Change direct requests and caller. Include a discarded success, a denial,
    # then a successful update and reads. None occurs in the recorded trace.
    xs = [call(5), call(9, rename(b"discarded", b"x"), False), call(11),
          call(10, rename(b"denied", b"z")), call(9, shared(b"dsl")), call(14)]
    # Unknown and short selectors, missing balanceOf argument, dirty address.
    xs[0:0] = [call(14, raw) for raw in
               ("0x12345678", "0x1234", "0x70a08231", "0x70a08231" + "ff" * 32)]
    xs.extend([call(14, invalid()[2], False), call(14, invalid()[5]), call(14)])
    # Reach a fresh LP key. Discard the second approval and read the first.
    owner = int(rows[14]["from"], 16)
    xs[4:4] = [call(14, f"0x095ea7b3{150:064x}{123:064x}"),
               call(14, f"0x095ea7b3{150:064x}{567:064x}", False),
               call(14, f"0xdd62ed3e{owner:064x}{150:064x}")]
    shares = share_requests(rows)
    xs.extend(shares)
    coins = coin_requests(rows)
    xs.extend(coins)
    local = local_requests(rows)
    xs.extend(local)
    moves = move_requests(rows)
    xs.extend(moves)
    path.write_text(json.dumps(xs))
    standalone = work / "pool"
    standalone.mkdir()
    for name in FILES:
        (standalone / name).write_bytes((package / name).read_bytes())
    proof = work / "Inputs.lean"
    p = subprocess.run([sys.executable, "-B", ROOT / "scripts/verify_three_pool.py", THREE,
                        standalone, "--link-peers", proof, "--native-images", "--replay", work,
                        "--requests", path], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert p.returncode == 0, p.stdout
    marker = "exact gas for the trace "
    report = json.loads(next(line.split(marker)[1] for line in p.stdout.splitlines() if marker in line))
    extra = report["journals"]["inputs"]
    assert extra["source"] == "requests" and extra["sha256"] == sha256(path.read_bytes()).hexdigest()
    assert extra["count"] == len(xs) and extra["audit"] == "JournalReplay.divergence"
    assert report["certificateSHA256"] == sha256(proof.read_bytes()).hexdigest()
    assert extra["universal"]["theorem"] == "JournalReplay.Linked"
    assert extra["automatic"]["theorem"] == "JournalReplay.Explained"
    assert extra["automatic"]["domain"] == "JournalReplay.requests"
    assert extra["localHistory"]["domain"] == "JournalReplay.requestsExcept"
    assert extra["localHistory"]["excluded"] == dict(target="lp", selector="0xe1430e06", minBytes=68)
    assert "CurveLP.External.rejection" in proof.read_text()
    assert "JournalReplay.LocalHistory boot body" in proof.read_text()
    assert "JournalReplay.PrefixHistory deployment lpAddress" in proof.read_text()
    assert "JournalReplay.foreignEntries" in proof.read_text()
    assert "JournalReplay.prefixHistory" in proof.read_text()
    assert extra["prefixHistory"]["methods"] == extra["localHistory"]["methods"] + ["set_name"]
    assert extra["prefixHistory"]["domain"] == "JournalReplay.direct"
    assert extra["prefixHistory"]["stop"] == "JournalReplay.Diagnosed"
    stable = extra["stableRole"]
    assert stable["theorem"] == "JournalReplay.StableRole" and stable["confirmedInTrace"]
    assert stable["excluded"] == "pool as top-level sender to LP"
    assert "JournalReplay.handoffConfirmed" in proof.read_text()
    assert "JournalReplay.stableRole" in proof.read_text()
    assert "JournalReplay.AfterSetup boot body" in proof.read_text()
    assert "JournalReplay.afterSetup joint stable" in proof.read_text()
    # The reference trace starts with setup. The selected requests start with
    # malformed calls and establish a role later, so only the prefix rule applies.
    assert extra["afterSetup"]["appliesToInputs"] is False
    assert extra["selectedNetwork"]["theorem"] == "JournalReplay.SelectedNetwork"
    assert "JournalReplay.SelectedNetwork boot body" in proof.read_text()
    assert "JournalReplay.selectedNetwork joint completed admissible" in proof.read_text()
    domain = extra["closedHistories"]
    assert domain["theorem"] == "JournalReplay.Participants.Closed"
    assert domain["domain"] == "JournalReplay.Participants.admit"
    assert f"0x{150:040x}" in domain["addresses"]
    assert "JournalReplay.Participants.Closed boot body" in proof.read_text()
    assert "JournalReplay.Participants.closed journals origins family stable query" in proof.read_text()
    ordinary = extra["ordinaryHistories"]
    assert ordinary["domain"] == "JournalReplay.Participants.admitDecoded"
    assert ordinary["appliesToInputs"] is False
    assert ordinary["excluded"] == dict(target="lp", selector="0xe1430e06", minBytes=68,
                                        value=0, minFrameGas=290, validTextBounds=[64, 32])
    assert "JournalReplay.Participants.closedDecoded journals origins family stable query" in proof.read_text()
    assert "(.decoded (Dynamic.fields DSL.CurveLP.rename.params) (CurveLP.price .set_name + 214)) ∧" in proof.read_text()
    book = extra["addressBook"]
    assert book["theorem"] == "JournalReplay.Participants.Certified"
    assert book["completion"]["scope"] == "JournalReplay.setupScope"
    assert book["lpPairsVisited"] == 1 and f"0x{150:040x}" in book["addresses"]
    for name in ("localFrames", "coinReads", "lpReads", "moveFrames"):
        if name != "localFrames":
            assert extra[name]["gas"] == dict(externalCalls=True, denialExtra=0 if name == "moveFrames" else 5)
            group = extra[name]
            side = "Move" if name == "moveFrames" else "Read"
            assert group["funded"]["theorem"] == f"ThreePool.{side}Forecast.FundedAfter"
            assert group["funded"]["rule"] == f"ThreePool.{side}Forecast.fundedAfter"
            assert not any("predict" in p or "peer model" in p for p in group["requires"])
            assert any("pool" in p for p in group["requires"]) == (name != "lpReads")
            assert any("sender" in p for p in group["requires"]) == (name == "moveFrames")
            assert "revert bytes" in extra[name]["result"]
        assert extra[name]["admitted"] == dict(
            rule="JournalReplay.Participants.PrefixResult.admitted", book=domain["book"],
            histories=["closedHistories", "ordinaryHistories"], cut="any request boundary")
    assert book["pairs"] == len(book["addresses"])**2
    assert book["cellsPerCoin"] == book["pairs"] + len(book["addresses"])
    assert "JournalReplay.Participants.Certified boot body" in proof.read_text()
    assert "JournalReplay.Participants.certify journals origins family stable completed" in proof.read_text()
    assert "JournalReplay.Participants.LeafAfter boot body" in proof.read_text()
    assert "JournalReplay.Participants.leafAfter active prior" in proof.read_text()
    assert "JournalReplay.Participants.ReadAfter boot body" in proof.read_text()
    assert "JournalReplay.Participants.readAfter active seedsOK prior" in proof.read_text()
    assert "JournalReplay.Participants.LocalAfter boot body" in proof.read_text()
    source = proof.read_text()
    assert "ThreePool.LocalFrames.afterPrefix (bs := ThreePool.LocalFrames.listed)" in source
    assert "ThreePool.Launch.Supports boot body init1 init2" in source
    assert "ThreePool.Launch.check launchInputs = true" in source
    assert "theorem deriveLaunch" in source
    assert "ThreePool.Launch.supports" in source
    for side in ("Move", "Read"):
        assert f"import Hence.ThreePool.{side}Budgets" in source
        assert f"ThreePool.{side}Forecast.After [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs" in source
        assert f"ThreePool.{side}Forecast.everyBudget active prior seedsOK disjoint" in source
        assert f"ThreePool.{side}Forecast.FundedAfter [(init1,image1),(init2,image2)]" in source
        assert f"ThreePool.{side}Forecast.fundedAfter" in source
    assert "have disjoint : ThreePool.MoveFrames.separated" in source
    assert "ThreePool.MoveFrames.After [(init1,image1),(init2,image2)] trace0 roots lpAddress books journalInputs" in source
    assert "journalInitial ThreePool.MoveFrames.listed ∧" in source
    assert "ThreePool.MoveFrames.afterPrefix (bs := ThreePool.MoveFrames.listed)" in source
    joint = extra["jointHistory"]
    assert joint["theorem"] == "JournalReplay.JointHistory"
    assert joint["onlyAt"] == {"target": "lp", "method": "set_name", "issuer": "different from pool"}
    assert joint["domain"] == "JournalReplay.direct" and joint["value"] == "Request.payable"
    assert joint["fee"] == "optional, keep=true if priced"
    assert joint["keep"] == [True, False]
    assert joint["shared"] == ["requests", "machine journal", "final ledger"]
    assert joint["stop"] == "unpayable request or precompile in first unsupported request tree"
    assert "JournalReplay.JointHistory boot body" in proof.read_text()
    assert "JournalReplay.jointHistory probe.1 probe.2 certifiedPrefix" in proof.read_text()
    assert "lpTags.eraseDups.length = 13" in proof.read_text()
    assert ".mergeSort = lpTags.mergeSort" in proof.read_text()
    assert extra["automatic"]["calldata"] == "any on pool and coins, local selectors on LP"
    probe = extra["probed"]
    assert probe["domain"] == "JournalReplay.complete" and probe["selected"]
    assert probe["calldata"] == "any on pool, coins and LP"
    assert probe["theorem"] == extra["automatic"]["theorem"] and probe["result"] == extra["automatic"]["result"]
    assert probe["diagnostic"]["theorem"] == "JournalReplay.Diagnosed"
    assert probe["diagnostic"]["domain"] == "JournalReplay.direct" and probe["diagnostic"]["indexBase"] == 0
    assert extra["lp"]["malformed"] == 4
    assert not extra["lp"]["covered"] and extra["lp"]["setName"] == 5
    combined = extra["lp"]["combined"]
    assert combined["covered"] and combined["selected"] == "JournalReplay.SelectedWriter"
    assert combined["methods"] == extra["lp"]["methods"] + ["set_name"]
    policy = combined["authorization"]
    assert policy["theorem"] == "JournalReplay.QueryWriterHistory"
    assert policy["getter"] == "owner()" and policy["includesDiscarded"]
    assert policy["condition"] == "direct set_name with issuer slot equal to the deployed pool"
    assert "JournalReplay.QueryWriterHistory deployment plan DSL.ThreePool.methods" in proof.read_text()
    dialogue = extra["lp"]["dialogues"]
    assert dialogue["theorem"] == "JournalReplay.Dialogues" and dialogue["count"] == 3
    assert dialogue["rejectedBeforeQuery"] == 2
    calls = extra["execution"]["calls"]
    check_move_frames(extra, calls[-len(moves):])
    reject_invalid_tables(extra, (package / "abi.json").read_bytes())
    calls = calls[:-len(moves)]
    check_local_frames(extra, calls[-len(local):])
    calls = calls[:-len(local)]
    check_coin_reads(extra, calls[-len(coins):])
    prior = calls[:-len(coins)]
    check_share_reads(extra, prior[-len(shares):])
    attempts = prior[:-len(shares)]
    assert all(t["status"] == "reverted" and t["output"] == "0x" and not t["logs"] and
               not t["children"] for t in attempts[:4])
    assert int(attempts[6]["output"], 16) == 123
    assert attempts[-4] == attempts[-1]
    assert all(t["status"] == "reverted" and t["output"] == "0x" and not t["logs"] and
               not t["children"] for t in attempts[-3:-1])
    assert dialogue["source"] == "executed STATICCALL" and dialogue["includesDiscarded"]
    assert dialogue["method"] == "set_name(string,string)" and dialogue["view"] == "owner()"
    assert "JournalReplay.Dialogues journalClient journalModels deployment journalInputs lpAddress" in proof.read_text()
    assert "JournalReplay.Catalogued deployment" in proof.read_text()
    assert "JournalReplay.Writable deployment lpAddress books" in proof.read_text()
    assert "JournalReplay.SelectedWriter deployment journalInputs lpAddress" in proof.read_text()
    assert "ThreePool.authorized ∧" in proof.read_text()
    assert "ThreePool.authorizedByPool" in proof.read_text()
    assert "JournalReplay.Partitioned deployment" in proof.read_text()
    assert proof.read_text().count("JournalReplay.Explained boot body") == 2
    assert "JournalReplay.automatic (providers := [lpAddress])" in proof.read_text()
    assert "JournalReplay.probed (providers := [lpAddress])" in proof.read_text()
    assert "JournalReplay.Diagnosed deployment lpAddress (CurveLP.Accepts .set_name)" in proof.read_text()
    assert "deployment.any (fun a => JournalReplay.complete a journalInputs) = true" in proof.read_text()
    assert "JournalReplay.Linked boot body" in proof.read_text()
    assert "JournalReplay.Eligible deployment journalKeys journalInputs" in proof.read_text()
    assert proof.read_text().count("JournalReplay.checkJournal.sound (by native_decide)") == 1
    for field in ("eligible", "probed", "balanced", "localABI", "written", "audited", "queries"):
        assert f"selectedJournal.{field}" in proof.read_text()
    cmd = ("verify", THREE, package, "--engine", "three-pool-linked", "--trust", "native",
           "--replay", work, "--requests", path)
    cli = hence(work, *cmd)["replay"]
    assert cli["journals"]["inputs"] == extra
    assert cli["certificateSHA256"] == report["certificateSHA256"]

    # An ordinary decoder revert is part of the prefix. Redirecting the issuer to
    # address 1 stops execution only when set_name tries to query it, even if discarded.
    change = call(5, f"0x1652e9fc{1:064x}")
    path.write_text(json.dumps([call(14, "0x1234"), change, call(9, keep=False), call(11)]))
    hence(work, *cmd, reject=f"Unsupported request index 2 (zero-based), target {change['to'].lower()}, "
                           f"selector 0xe1430e06, LP issuer 0x{1:040x}.")
    path.write_text(json.dumps([call(14) | {"to": rows[14]["from"]}]))
    hence(work, *cmd, reject="Expected direct requests to the pool, LP or coins")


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
    replay = hence(work, *cmd)["replay"]
    lp = replay["lpModel"]
    assert replay["journals"]["queries"] == dict(
        theorem="ProjectReplay.QueriesFromActivation", provider="lp", selectors="all", scan="Query.only",
        scope="every direct LP call after any admitted prefix",
        result=["Gate.Intact", "readOnly subtree", "pool StrictStep"], includesReverts=True, model="pool",
        authorization=dict(method="set_name(string,string)",
                           when="accepted header and current issuer equals pool",
                           success=["pool unlocked", "sender equals current pool owner"]))
    selected = replay["journals"]["inputs"]
    assert selected["source"] == "trace inputs" and selected["count"] == 16 + len(invalid())
    assert selected["keys"] == ["Leaf.Ledger.separated", "TokenPeers.separate"]
    assert selected["probed"]["selected"] and selected["probed"]["domain"] == "JournalReplay.complete"
    assert not selected["lp"]["covered"] and selected["lp"]["setName"] == 5 + len(invalid())
    assert selected["lp"]["combined"]["theorem"] == "JournalReplay.Writable"
    assert selected["lp"]["combined"]["covered"]
    assert selected["lp"]["dialogues"]["count"] == 5
    assert selected["lp"]["dialogues"]["rejectedBeforeQuery"] == len(invalid())
    inputs(work, package, rows)
    launch = replay["activation"]["launch"]
    assert launch["theorem"] == "ThreePool.Launch.Supports"
    assert launch["historyWitness"] == "empty"
    assert launch["policies"] == ["handoff", "decoded"]
    mixed = replay["activation"]["interleaved"]
    assert lp["methods"] == 14 and lp["queries"]["visits"] == 5 + len(invalid()) and lp["excluded"] == []
    assert mixed["lp"] == "ABI selectors except set_name"
    assert mixed["lpAccounting"]["writable"]["sampledVisits"] == 8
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
    hence(work, *cmd, reject="native_decide")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    # Use the same Cancun receipt rules as the gas-bound suite. The system
    # Anvil may apply a calldata gas floor even with --hardfork cancun.
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with TemporaryDirectory() as tmp:
        test(Path(tmp), args.package.resolve())
    print("Verified LP queries and rejected a mutable call and a forged owner reply")
