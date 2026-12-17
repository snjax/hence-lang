"""Check typed AMM entry guards with linked DSL tokens and independent Cancun receipts."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain, encode, hexfile
import fixed_project
from run import toolchain
from test_fixed_send_errors import market
from test_fixed_move_guards import guarded_token


def requests(rpc, liquidity, *, reject_transfer=False):
    owner = rpc.call("eth_accounts")[0]
    roles = ["coinX", "coinY", *(["shares"] if liquidity else [])]
    # CREATE addresses for this account at nonce 0..3, checked against Anvil below.
    addresses = ["0x" + rpc.keccak(bytes.fromhex("d694"+owner[2:]) + bytes([nonce or 128]))[-40:]
                 for nonce in range(len(roles)+1)]
    coins, pool = addresses[:-1], addresses[-1]
    x, y = coins[:2]
    rows, failures = [], {}

    def send(to, data, **kw):
        # Neither DSL reads the timestamp. The input-only replay fixes it to zero.
        rows.append({"from": owner, "to": to, "gasLimit": 1_000_000, "input": data, "timestamp": 0, **kw})

    def data(signature, *args):
        return rpc.keccak(signature.encode())[:10] + encode(args)

    def refuse(call, payload, children=0):
        failures[len(rows)] = payload, children
        send(pool, call)

    supply = 10_000_000
    for role, token in zip(roles, coins, strict=True):
        send(token, "0x"+encode([supply]), role=role)
    send(pool, "0x"+encode(coins), role="market")
    if reject_transfer:
        failures[len(rows)] = data("Insufficient(address,uint256,uint256)", owner, supply, supply+1), 0
        send(x, data("transfer(address,uint256)", pool, supply+1))
    for token in coins:
        send(token, data("approve(address,uint256)", pool, supply))
    if liquidity:
        send(coins[2], data("transfer(address,uint256)", pool, supply))
        seed = data("seed(uint256,uint256)", 100_000, 130_000)
        send(pool, seed)
        refuse(seed, data("AlreadySeeded(uint256)", 100_000))
        send(pool, data("addLiquidity(uint256,uint256,uint256)", 200, 200, 260))
        send(pool, data("removeLiquidity(uint256,uint256,uint256)", 100, 100, 130))
    else:
        for token, amount in ((x, 100_000), (y, 130_000)):
            send(token, data("transfer(address,uint256)", pool, amount))
    for side in "XY":
        sell = f"sell{side}(uint256,uint256)"
        refuse(data(sell, 0, 42), data("EmptyInput(uint256)", 0))
        refuse(data(sell, 0), "0x")  # too short for the entry guard
        refuse(data(sell, 100, supply), "0x", 4)  # transferFrom followed by a failed minimum
        send(pool, data(f"quote{side}(uint256)", 100))
        send(pool, data(sell, 100, 1))
    return rows, failures


def compare(rpc, rows, failures, package, history):
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    scope = history["scopes"]["provider1"]["roles"]
    expected = [[rows[0]["from"], history["addresses"]["market"]]]
    assert set(scope) == set(history["addresses"]) - {"market"}
    assert all(role["allowances"] == expected for role in scope.values())

    def token_state():
        # Check the very cells touched by transferFrom, even when it succeeded
        # in a child frame and the AMM reverted in a later guard.
        owner, pool = rows[0]["from"], history["addresses"]["market"]
        calls = [rpc.keccak(sig.encode())[:10] + encode(args) for sig, args in (
            ("balanceOf(address)", [owner]), ("balanceOf(address)", [pool]),
            ("allowance(address,address)", [owner, pool]))]
        return [rpc.call("eth_call", {"to": address, "data": payload}, "latest")
                for role, address in history["addresses"].items() if role != "market" for payload in calls]

    for i, (row, actual) in enumerate(zip(rows, history["execution"], strict=True)):
        tx = {"from": row["from"], "gas": hex(row["gasLimit"]), "data": row["input"]}
        create = "role" in row
        if create:
            image = package / ("client" if row["role"] == "market" else "provider1")
            tx["data"] = "0x" + hexfile(image / "creation.hex").hex() + row["input"][2:]
        else:
            tx["to"] = row["to"]
        if i in failures:
            before = token_state()
        receipt = rpc.send(tx)
        assert receipt["status"] == ("0x0" if i in failures else "0x1"), (i, receipt)
        if create:
            assert receipt["contractAddress"] == row["to"]
            assert rpc.call("eth_getCode", row["to"], "latest") == "0x" + hexfile(image / "runtime.hex").hex()
            status, payload, children = "created", "runtime", 0
        else:
            frame = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
            status = "reverted" if i in failures else "returned"
            payload, children = frame.get("output", "0x"), len(frame.get("calls", []))
            if i in failures:
                assert (payload, children) == failures[i] and not receipt["logs"], (i, frame)
                assert token_state() == before
                if children:
                    assert frame["calls"][2]["output"] == "0x" + encode([1])
        assert actual == dict(status=status, output=payload, logs=len(receipt["logs"]),
                              children=children, keep=True, gasUsed=int(receipt["gasUsed"], 16)), (i, actual, receipt)


def check(folder, liquidity, *, guarded=False, optimize=False):
    name = "GuardedLiquidity" if liquidity else "GuardedMarket"
    source = folder / f"{name}.lean"
    source.write_text(market(liquidity))
    manifest, inputs, package = folder / f"{name}.json", folder / "inputs.json", folder / name
    provider = ROOT / "examples/fixed/Token.lean"
    if guarded:
        provider = folder / "Token.lean"
        provider.write_text(guarded_token("Token", typed=True))
    config = dict(client=source.name, providers=str(provider.resolve()), rules=dict(infer=True),
                  history=dict(file=inputs.name, clientRole="market", inputs=True))
    if optimize:
        config["optimization"] = "auto-latest"
    manifest.write_text(json.dumps(config))
    with chain.anvil() as rpc:
        rows, failures = requests(rpc, liquidity, reject_transfer=guarded)
        inputs.write_text(json.dumps(rows))
        fixed_project.run("build", manifest, package, "native")
        history = linked_checks(package, name, liquidity)
        if guarded:
            linked = (package / "Linked.lean").read_text()
            assert "Provider1.abi.jsonWithErrors (declared_errors Provider1DSL.Token)" in linked
            if optimize:
                options = json.loads((package / "project.json").read_bytes())["imageOptions"]["provider1"]
                assert options["guarded"] and not (options.get("packed_entry") or options.get("stack_windows"))
        compare(rpc, rows, failures, package, history)
        print(name, len(rows), "deployments and calls,", len(failures), "reverts,", history["nested"],
              "nested calls,", history["gasUsed"], "gas, matched Anvil")


def linked_checks(package, name, liquidity):
    plan = json.loads((package / "project.json").read_bytes())
    assert plan["roles"] == dict.fromkeys(["coinX", "coinY", *(["shares"] if liquidity else [])], "provider1")
    assert plan["peerScopeSource"] == "execution"
    assert plan["flowCoverage"] == "all sequence methods"
    assert plan["quoteCoverage"] == "all remote views"
    assert len(plan["product"]) == len(plan["quote"]) == 2
    assert len(plan["liquidity"]) == (3 if liquidity else 0)
    linked = (package / "Linked.lean").read_text()
    assert "ProjectSymbolic.Automatic init0 image0" in linked
    assert "ProjectSymbolic.AutomaticAfter init0 image0" in linked
    assert linked.count("ProjectSymbolic.startedDomain trace0 ") == len(plan["roles"])
    assert f"errors := declared_errors ClientDSL.{name}" in linked
    assert "Batch.ProjectReplay.firstDivergence " in linked
    for clause in ("Standard", "Physical", "Matches", "Settles"):
        assert f"Batch.Asset.{clause} Provider1.accountBase " in linked
    assert "Batch.PairHistory.CompleteFlows " in linked and "Batch.PairHistory.CompleteQuotes " in linked
    if liquidity:
        assert "Batch.Asset.SupplyReceipt Provider1.accountBase " in linked
        assert "Batch.Asset.MixedCheckedStock " in linked
    return plan["history"]


def pin_anvil():
    # Later Anvil releases can apply the calldata floor to a Cancun rejection.
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    pin_anvil()
    with TemporaryDirectory() as tmp:
        check(Path(tmp), False)
        check(Path(tmp), True, guarded=True, optimize=True)
