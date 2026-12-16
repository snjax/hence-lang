"""Export mined Anvil receipts and call frames in the project replay format."""
import csv
import io
import json


def frame(call):
    row = {k: call[k] for k in ("type", "from", "to", "input")}
    row.update(value=int(call.get("value", "0x0"), 16), output=call.get("output", "0x"),
               error=call.get("error"))
    if call.get("calls"):
        row["children"] = [frame(child) for child in call["calls"]]
    return row


def record(rpc, roles, codes, methods):
    """Read a fresh chain. The last deployment is the client.

    codes maps roles to (initcode, runtime). Constructors must succeed. All
    top-level calls target declared deployments. methods maps selectors to
    labels for the human-readable gas table only.
    """
    rows, gas, deployed = [], [], {}
    for number in range(1, int(rpc("eth_blockNumber"), 16)+1):
        block = rpc("eth_getBlockByNumber", hex(number), True)
        for tx in block["transactions"]:
            assert not tx.get("accessList")
            h = tx["hash"]
            receipt = rpc("eth_getTransactionReceipt", h)
            assert receipt["blockHash"] == block["hash"]
            row = frame(rpc("debug_traceTransaction", h, {"tracer": "callTracer"}))
            assert (row["from"], row["input"], row["value"]) == (tx["from"], tx["input"], int(tx["value"], 16))
            if tx.get("to") is None:
                role = roles[len(deployed)]
                init, runtime = codes[role]
                assert row["type"] == "CREATE" and row["to"] == receipt["contractAddress"]
                assert row["to"] not in deployed and row["input"].startswith("0x"+init.hex())
                assert row["output"] == "0x"+runtime.hex()
                deployed[row["to"]] = role
                row.update(input="0x"+row["input"][2+2*len(init):], output="runtime")
                method = "constructor"
                group = "deployMarket" if role == roles[-1] else "deployToken"
            else:
                assert row["type"] == "CALL" and row["to"] == tx["to"]
                role = deployed[tx["to"]]
                method = methods[row["input"][:10]]
                group = "market" if role == roles[-1] else "direct"
            ok = receipt["status"] == "0x1"
            assert ok == (row["error"] is None)
            logs = [{k: log[k] for k in ("address", "topics", "data")} for log in receipt["logs"]]
            row.setdefault("children", [])
            row.update(index=len(rows)+1, group=group, role=role, method=method, ok=ok, logs=logs,
                       timestamp=int(block["timestamp"], 16), gasLimit=int(tx["gas"], 16))
            rows.append(row)
            gas.append(int(receipt["gasUsed"], 16))
    assert tuple(deployed.values()) == roles
    return rows, gas


def serialize(rows, gas, name):
    f = io.StringIO()
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    keys = ("index", "group", "role", "method", "ok")
    writer.writerow([*keys, "children", "logs", name])
    for row, cost in zip(rows, gas, strict=True):
        writer.writerow([*(row[k] for k in keys), len(row["children"]), len(row["logs"]), cost])
    return {"history.jsonl": "".join(json.dumps(row, sort_keys=True, separators=(",", ":"))+"\n" for row in rows),
            "gas.tsv": f.getvalue()}
