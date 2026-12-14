"""Independent seeded V1 scenarios. Do not use these results to select a build."""
import argparse
from collections import Counter
import json
from hashlib import sha256

from bench import (ROOT, ETH, DEADLINE, MAX, Scenario, compile_code, local_node, signatures,
                   gas_rows, digest, verify, code_info)

ABI = json.loads((ROOT / "upstream/uniswap_exchange.json").read_text())
FUNCTIONS = {x["name"]: x for x in ABI if x["type"] == "function" and x["name"] != "__default__"}
EVENTS = [x for x in ABI if x["type"] == "event"]
PROFILES = [(17, 6), (37, 15), (101, 63), (337, 237), (541, 625), (991, 1694)]


def signature(item):
    return item["name"] + "(" + ",".join(p["type"] for p in item["inputs"]) + ")"


def assert_words(hexdata, layout):
    assert hexdata.startswith("0x") and len(hexdata) == 2 + 64*len(layout)
    for i, p in enumerate(layout):
        value = int(hexdata[2+64*i:66+64*i], 16)
        if p["type"] == "address":
            assert value < 2**160
        elif p["type"] == "bool":
            assert value in (0, 1)
        else:
            assert p["type"] in ("uint256", "bytes32")


def check_abi(case):
    methods, events = Counter(), Counter()
    abi_topics = {case.rpc("web3_sha3", "0x"+signature(x).encode().hex()): x for x in EVENTS}
    abi_selectors = {case.sigs[k]: x for k, x in FUNCTIONS.items()}
    nonpayable = []
    for row in case.trace:
        tx = row["tx"]
        if tx["to"] not in (case.a, case.b):
            continue
        if tx["data"] == "0x":
            assert row["return"] == "0x"
            methods["__default__"] += 1
        else:
            method = abi_selectors[tx["data"][:10]]
            methods[method["name"]] += 1
            assert_words("0x"+tx["data"][10:], method["inputs"])
            assert_words(row["return"], method["outputs"])
            if not method["payable"]:
                assert int(tx["value"], 16) == 0
                nonpayable.append(("eth_call", [{**tx, "value": "0x1"}, "latest"]))
        for who, topics, data in row.get("logs", []):
            if who not in (case.a, case.b):
                continue
            event = abi_topics[topics[0]]
            events[event["name"]] += 1
            indexed = [f for f in event["inputs"] if f["indexed"]]
            plain = [f for f in event["inputs"] if not f["indexed"]]
            assert len(topics) == 1 + len(indexed)
            for topic, field in zip(topics[1:], indexed):
                assert_words(topic, [field])
            assert_words(data, plain)
    assert set(methods) == set(FUNCTIONS) | {"__default__"}
    assert set(events) == {item["name"] for item in EVENTS}
    # Replaying nonpayable calls after the run checks rejection, not its specific cause.
    assert all(isinstance(x, dict) for x in case.rpc.batch(nonpayable, permit_revert=True))
    return methods, events


def scenario(rpc, fixture, selectors, creation, seed, scale):
    def draw(name, maximum):
        raw = sha256(f"{seed}/{name}".encode()).digest()
        return int.from_bytes(raw, "big") % maximum

    def inspect(pool, method, *args):
        tx = s.tx(pool, s.data(method, *args))
        result = rpc("eth_call", tx, "latest")
        s.trace.append({"tx": tx, "return": result, "tag": method})

    s = Scenario(rpc, fixture, selectors)
    s.a, s.b = (s.deploy(creation)[0] for _ in range(2))
    s.runtime = rpc("eth_getCode", s.a, "latest")
    s.prepare_checks()
    s.example = {}
    reserves = {}
    d = DEADLINE
    inspect(s.a, "setup", s.t1)
    for i, (pool, token) in enumerate(((s.a, s.t1), (s.b, s.t2))):
        s.act("setup"+str(i), "register", token, pool, target=s.registry, measure=False)
        s.act("approve"+str(i), "approve", pool, MAX, target=token, measure=False)
        x = scale*ETH*(1+i) + draw("ETH"+str(i), ETH)
        y = x*(20+draw("price"+str(i), 19981)) + draw("token"+str(i), ETH)
        reserves[pool] = x, y
        s.act("initial"+str(i), "addLiquidity", 0, y, d, value=x, target=pool, measure=False)
    for name, method in FUNCTIONS.items():
        if method["constant"]:
            args = {"balanceOf": [s.alice], "allowance": [s.alice, s.bob]}.get(name, [ETH] if method["inputs"] else [])
            inspect(s.a, name, *args)
    first = reserves[s.a][0]//100
    s.act("addLiquidity", "addLiquidity", 1, MAX, d, value=first)
    s.act("removeLiquidity", "removeLiquidity", first//2, 1, 1, d)
    s.act("approve", "approve", s.bob, first)
    s.act("transfer", "transfer", s.bob, first)
    s.act("transferFrom", "transferFrom", s.alice, s.carol, first if seed % 3 == 1 else first//2, sender=s.bob)
    s.act("fallback", "0x", value=first//50)
    for src, peer, out_token, prefix in ((s.a, s.b, s.t2, "A"), (s.b, s.a, s.t1, "B")):
        x, y = reserves[src]
        z, w = reserves[peer]
        for mode in ("Swap", "Transfer"):
            recipient = () if mode == "Swap" else (s.carol,)
            for kind in ("Input", "Output"):
                is_in = kind == "Input"
                fraction = 1 + draw(prefix+mode+kind, 1800)
                eth, token = x*fraction//10**6, y*fraction//10**6
                name = "ethToToken" + mode + kind
                value = eth if is_in else 2*eth
                if not is_in and scale % 2:
                    # Alternate an exact payment (no change) with a quoted cap and refund.
                    inspect(src, "getEthToTokenOutputPrice", token)
                    value = int(s.trace[-1]["return"], 16)
                s.act(prefix+name, name, 1 if is_in else token, d, *recipient, value=value, target=src)
                name = "tokenToEth" + mode + kind
                s.act(prefix+name, name, token if is_in else eth, 1 if is_in else MAX, d, *recipient, target=src)
                for route, target in (("Token", out_token), ("Exchange", peer)):
                    name = "tokenTo" + route + mode + kind
                    s.act(prefix+name, name, token if is_in else w*fraction//10**6,
                          1 if is_in else MAX, 1 if is_in else z, d, *recipient, target, target=src)
    s.reserves = list(reserves.values())
    s.methods, s.events = check_abi(s)
    return s


def run():
    fixture = compile_code("Fixture.sol", "Solidity", 200)
    original = (ROOT/"upstream/exchange.txt").read_text().strip()
    candidate = (ROOT/"creation.hex").read_text().strip()
    summary = json.loads((ROOT/"results.json").read_text())
    counts, event_counts = Counter(), Counter()
    results = []
    with local_node() as rpc:
        selectors = signatures(rpc)
        for seed, scale in PROFILES:
            runs = []
            for code, label in ((original, "original"), (candidate, "candidate")):
                point = rpc("evm_snapshot")
                case = scenario(rpc, fixture, selectors, code, seed, scale)
                assert code_info(case.runtime) == summary[label]["runtime"]
                runs.append(case)
                if not rpc("evm_revert", point):
                    raise RuntimeError("Cannot reset the local chain")
            before, after = runs
            verify(before, after)
            counts.update(before.methods)
            event_counts.update(before.events)
            gas = gas_rows(before, after)
            sums = {field: sum(row[field] for row in gas.values()) for field in ("original", "candidate", "saved")}
            print(seed, sums, len(gas), flush=True)
            results.append({"seed": seed, "initial_eth_and_tokens": before.reserves,
                            "exact_payment": bool(scale % 2), "full_allowance_spent": seed % 3 == 1,
                            "trace_sha256": digest(before.trace), "trace_steps": len(before.trace),
                            "gas_sum": sums, "gas": gas})
    rows = [row for r in results for row in r["gas"].values()]
    return {"calls": {signature(m): counts[name] for name, m in FUNCTIONS.items()},
            "fallback": counts["__default__"], "events": {signature(e): event_counts[e["name"]] for e in EVENTS},
            "measurements": len(rows), "cheaper": sum(r["saved"] > 0 for r in rows),
            "equal": sum(r["saved"] == 0 for r in rows), "costlier": sum(r["saved"] < 0 for r in rows),
            "sums": {field: sum(row[field] for row in rows) for field in ("original", "candidate", "saved")},
            "profiles": results}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = json.dumps(run(), indent=2)+"\n"
    path = ROOT / "matrix.json"
    if args.check:
        assert result == path.read_text()
    else:
        path.write_text(result)
    print("verified matrix.json")
