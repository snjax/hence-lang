"""Replay the proved frame-entry costs on a local Cancun EVM.

    python3 -B scripts/test_fixed_funding.py bundle [bundle ...]
"""
import json
from pathlib import Path
import re
import sys

from allowance_fixture import chain, encode, signature
from fixed_token_fixture import TokenFixture


def budgets(source):
    statement = source.split("def funded (", 1)[1].split("def TokenDelivery", 1)[0]
    result = {}
    for prefix, op in (("reads", r"read(?:Group)?"), ("moves", "move")):
        methods = json.loads(re.search(prefix + r"\.map \(·\.header\.canonical\) = (\[.*\])", statement)[1])
        values = json.loads(re.search(op + r"Costs router [^\n]+\n\s*= some (\[.*\])", statement)[1])
        result.update(zip(methods, values, strict=True))
    return result


def exercise(rpc, bundle):
    package = bundle / "package"
    abi = json.loads((package / "abi.json").read_text())
    expected = {signature(row): (row["stateMutability"], [out["type"] for out in row["outputs"]])
                for row in abi if row["type"] == "function"}
    if "supply(uint256,uint256)" in expected:
        from test_fixed_product import exercise as swaps
        return swaps(rpc, package, budgets=budgets((bundle / "TokenLink.lean").read_text()))
    if set(expected) == {"sellX(uint256)", "sellY(uint256)"}:
        from test_reserve_quotes_evm import exercise as quotes
        return quotes(rpc, package, budgets=budgets((bundle / "TokenLink.lean").read_text()))
    f = TokenFixture(rpc, package, expected)
    payer, left, right = rpc.call("eth_accounts")[1:4]
    client = f.install(f.deployer, f.token)
    f.fund(payer, 200)
    f.approve(payer, client, 100)
    plan = budgets((bundle / "TokenLink.lean").read_text())
    assert plan
    args = {"split": [left, right, 3, 4], "collect": [11], "balance": [],
            "sync": [payer], "live": [payer, client]}
    for method, bound in plan.items():
        name = method.partition("(")[0]
        data = f.tags[name] + encode(args[name])
        tx = bound_transaction(payer, client, data, bound)
        logs = check_trace(rpc, method, tx, bound, 2 if name == "split" else 1)
        receipt = rpc.send(tx)
        assert receipt["status"] == "0x1", (method, bound, receipt)
        assert len(receipt["logs"]) == logs


def bound_transaction(payer, client, data, bound):
    # A legacy transaction without access list on Cancun.
    intrinsic = 21000 + sum(16 if b else 4 for b in bytes.fromhex(data[2:]))
    return {"from": payer, "to": client, "data": data, "gas": hex(intrinsic + bound)}


def check_trace(rpc, method, tx, bound, children):
    trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})
    steps = trace["structLogs"]
    assert int(str(steps[0]["gas"]), 0) == bound
    assert steps[-1]["op"] in ("RETURN", "STOP")
    calls = [s for s in steps if s["depth"] == 1 and s["op"] in ("CALL", "STATICCALL")]
    assert len(calls) == children
    print(method, "frame bound", bound, "consumed before refunds",
          bound - int(str(steps[-1]["gas"]), 0))
    return sum(s["op"] == "CALL" for s in calls)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) < 2:
        raise SystemExit("provide one or more funded certificate directories without -O")
    with chain.anvil() as rpc:
        for folder in sys.argv[1:]:
            exercise(rpc, Path(folder))
