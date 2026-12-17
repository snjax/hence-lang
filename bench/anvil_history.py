"""Export mined Anvil receipts and call frames in the project replay format."""
import csv
import io
import json


def frame(call, detailed=False, *, child=False):
    row = {k: call[k] for k in ("type", "from", "to", "input")}
    row.update(value=int(call.get("value", "0x0"), 16), output=call.get("output", "0x"),
               error=call.get("error"))
    if detailed and child:
        row.update(gas=int(call["gas"], 16), gasUsed=int(call["gasUsed"], 16))
    if detailed or call.get("calls"):
        row["children"] = [frame(sub, detailed, child=True) for sub in call.get("calls", [])]
    return row


def balances(rpc, accounts, block):
    return {addr: int(rpc("eth_getBalance", addr, block), 16) for addr in accounts}


def record(rpc, roles, codes, methods, *, accounts=(), clients=None, access_lists=None):
    """Read a fresh chain. The last deployment is the default client.

    codes maps roles to (initcode, runtime). Constructors must succeed. All
    top-level calls target declared deployments. methods maps selectors to
    labels for the human-readable gas table only. Pass accounts to capture
    ETH settlement after every transaction and gas on all nested frames.
    This requires one transaction per block. Optional access_lists pins the
    expected RPC lists by 1-based transaction index (unspecified means empty).
    """
    if clients is None:
        clients = (roles[-1],)
    rows, gas, deployed = [], [], {}
    for number in range(1, int(rpc("eth_blockNumber"), 16)+1):
        block = rpc("eth_getBlockByNumber", hex(number), True)
        for tx in block["transactions"]:
            access = tx.get("accessList", [])
            if access_lists is not None and access != access_lists.get(len(rows) + 1, []):
                raise ValueError(f"unexpected access list at transaction {len(rows) + 1}")
            h = tx["hash"]
            receipt = rpc("eth_getTransactionReceipt", h)
            assert receipt["blockHash"] == block["hash"]
            trace = rpc("debug_traceTransaction", h, {"tracer": "callTracer"})
            row = frame(trace, bool(accounts))
            # Empty lists have always been implicit in the serialized histories.
            if access != []:
                row["accessList"] = access
            if accounts:
                assert len(block["transactions"]) == 1 and block["miner"] not in accounts
                assert int(trace["gasUsed"], 16) == int(receipt["gasUsed"], 16)
                row.update(effectiveGasPrice=int(receipt["effectiveGasPrice"], 16),
                           balances=balances(rpc, accounts, hex(number)))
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
                group = "deployMarket" if role in clients else "deployToken"
            else:
                assert row["type"] == "CALL" and row["to"] == tx["to"]
                role = deployed[tx["to"]]
                method = methods[row["input"][:10]]
                group = "market" if role in clients else "direct"
            ok = receipt["status"] == "0x1"
            assert ok == (row["error"] is None)
            logs = [{k: log[k] for k in ("address", "topics", "data")} for log in receipt["logs"]]
            row.setdefault("children", [])
            row.update(index=len(rows)+1, group=group, role=role, method=method, ok=ok, logs=logs,
                       timestamp=int(block["timestamp"], 16), gasLimit=int(tx["gas"], 16))
            rows.append(row)
            gas.append(int(receipt["gasUsed"], 16))
    if access_lists is not None and any(type(i) is not int or not 1 <= i <= len(rows)
                                        for i in access_lists):
        raise ValueError("invalid transaction index in access lists")
    assert tuple(deployed.values()) == roles
    return rows, gas


def descendants(row):
    for child in row.get("children", []):
        yield child
        yield from descendants(child)


def serialize(rows, gas, name):
    f = io.StringIO()
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    keys = ("index", "group", "role", "method", "ok")
    writer.writerow([*keys, "children", "logs", name])
    for row, cost in zip(rows, gas, strict=True):
        writer.writerow([*(row[k] for k in keys), sum(1 for _ in descendants(row)), len(row["logs"]), cost])
    return {"history.jsonl": "".join(json.dumps(row, sort_keys=True, separators=(",", ":"))+"\n" for row in rows),
            "gas.tsv": f.getvalue()}
