"""Feed each historical 3pool action and its complete token transcript to Lean."""
import json
import subprocess

from history_abi import CURVE, ROOT, OUT, index, read

if not __debug__:
    raise RuntimeError("Run without -O")


def words(data):
    assert data.startswith("0x") and (len(data) - 2) % 64 == 0
    return [int(data[i:i + 64], 16) for i in range(2, len(data), 64)]


def reason(data):
    if data == "0x":
        return ""
    assert data[:10] == "0x08c379a0"
    raw = bytes.fromhex(data[10:])
    n = int.from_bytes(raw[32:64], "big")
    assert raw[:32] == (32).to_bytes(32, "big") and len(raw) == 64 + 32*((n + 31)//32)
    assert not any(raw[64 + n:]) and n
    return raw[64:64+n].decode()


def event(e, log):
    # The historical topics are a leading group of static scalars.
    count = e.indexed.count("1")
    assert e.indexed == "1"*count + "0"*(len(e.inputs) - count)
    assert len(log["topics"]) == 1 + count
    return [e.signature, [int(t, 16) for t in log["topics"][1:]] + words(log["data"])]


def payload():
    obs = read(CURVE / "observations.json")
    pool_abi = index(read(CURVE / "abi.json"))
    events = {e.wire: e for e in pool_abi.values() if e.kind == "event"}
    token_abi = index(read(OUT / "curve_lp.abi.json"))
    tokens = {e.wire: e for e in token_abi.values() if e.kind == "function"}
    token_events = {e.wire: e for e in token_abi.values() if e.kind == "event"}
    first = obs["initial_add"]["trace"]
    pool, sender = first["to"], first["from"]
    # Fixed deployment order and timestamp from experiment/curve/bench.py.
    lp = first["calls"][0]["to"]
    coins = [c["to"] for c in first["calls"] if int(c["to"], 16) != 4
             and c["input"][:10] == "0x23b872dd"]
    assert len(set([lp, pool, *coins])) == 5 and len(coins) == 3
    args = [int(a, 16) for a in [sender, *coins, lp]] + [2000, 4000000, 5000000000]
    entries = []
    copies = 0
    for label, row in obs.items():
        t = row["trace"]
        assert t["from"] == sender and t["to"] == pool and int(t["value"], 16) == 0
        sig = row["signature"]
        assert pool_abi["function", sig].wire == t["input"][:10]
        assert row["success"] == ("error" not in t)
        calls = []
        for c in t["calls"]:
            assert c["from"] == pool and not c["calls"] and "error" not in c
            assert int(c.get("value", "0x0"), 16) == 0
            if int(c["to"], 16) == 4:
                assert c["input"] == c["output"] and c["type"] == "CALL"
                copies += 1
                continue
            assert c["to"] in [*coins, lp] and c["type"] in ("STATICCALL", "CALL")
            sig_child = tokens[c["input"][:10]].signature
            calls.append(dict(signature=sig_child, target=int(c["to"], 16),
                              static=c["type"] == "STATICCALL", args=words("0x" + c["input"][10:]),
                              output=words(c["output"])))
        logs = [event(events[e["topics"][0]], e) for e in row["logs"] if e["address"] == pool]
        child_logs = []
        for item in row["logs"]:
            if item["address"] == pool:
                assert item == row["logs"][-1]
                continue
            desc = token_events[item["topics"][0]]
            _, values = event(desc, item)
            child_logs.append([int(item["address"], 16), [desc.name, values]])
        data = t.get("output", "0x")
        entries.append(dict(label=label, signature=sig, args=words("0x" + t["input"][10:]),
                            timestamp=row["timestamp"], success=row["success"],
                            reason="" if row["success"] else reason(data),
                            output=words(data) if row["success"] else [],
                            calls=calls, logs=logs, childLogs=child_logs, **{
                                k: row["state"][k] for k in
                                ("reserves", "wallet", "inPool", "lpBalance", "lpSupply")}))
    assert len(entries) == 34
    print(sum(len(x["calls"]) for x in entries), "token calls,", copies, "identity copies,",
          sum(len(x["logs"]) for x in entries), "pool events", flush=True)
    return dict(sender=int(sender, 16), pool=int(pool, 16), initialTime=1700000050,
                arguments=args, entries=entries)


if __name__ == "__main__":
    subprocess.run(["lake", "env", "lean", "--run", "bench/ThreePool.lean"],
                   input=json.dumps(payload()), cwd=ROOT, text=True, check=True)
