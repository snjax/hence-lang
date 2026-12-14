"""Inventory historical pool ABIs and observations against the Lean profiles."""
import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Use Python without -O")

ROOT = Path(__file__).resolve().parents[1]
EXP = ROOT / "experiment"
UNI = EXP / "uniswap"
CURVE = EXP / "curve"
LINK = ROOT / "bench/results/linked"
OUT = LINK.parent / "history"
SOURCES = {"uniswap": UNI / "upstream/uniswap_exchange.vy",
           "curve": CURVE / "StableSwap3Pool.vy", "curve_lp": CURVE / "CurveTokenV2.vy"}
PROFILES = {"uniswap": ("V1", "Liquidity"), "curve": ("Stable",), "curve_lp": ("Token",)}


def read(path):
    return json.loads(path.read_bytes())


def binary(path):
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def table(rows):
    return "".join("\t".join(map(str, row)) + "\n" for row in rows)


def signature(x):
    name = x.get("name", x["type"])
    if name == "__default__":
        return "fallback()"
    return name + "(" + ",".join(p["type"] for p in x["inputs"]) + ")"


def shape(x):
    """Keep wire types, output tuple, mutability, anonymity and indexed flags."""
    if x["type"] == "event":
        return "event", signature(x), "anonymous" if x["anonymous"] else "named", "".join(
            str(int(p["indexed"])) for p in x["inputs"])
    mut = x.get("stateMutability") or ("view" if x["constant"] else "payable" if x["payable"] else "nonpayable")
    kind = "fallback" if x.get("name") == "__default__" else x["type"]
    return kind, signature(x), mut, ",".join(o["type"] for o in x["outputs"]) or "-"


def source_line(src, x):
    pattern = r"^(?:(?:def|event) )?" + re.escape(x.get("name", "__init__")) + r"(?:\(|:)"
    lines = [i for i, line in enumerate(src.splitlines(), 1) if re.match(pattern, line)]
    assert len(lines) == 1, (pattern, lines)
    return lines[0]


# Manual reading of the declarations, separate from the mechanical ABI test.
# References in the last column are defined in results/history/README.md.
def obligation(pool, name):
    if pool == "uniswap":
        pair = re.fullmatch("(ethToToken|tokenToEth|tokenToToken|tokenToExchange)(Swap|Transfer)(Input|Output)", name)
        if pair:
            route, mode, amount = pair.groups()
            op = {"ethToToken": ("swapA", "buyB"), "tokenToEth": ("swapB", "buyA")}
            near = op.get(route, ("-", "-"))[amount == "Output"]
            path = {"ethToToken": "U3", "tokenToEth": "U4", "tokenToToken": "U5", "tokenToExchange": "U6"}
            return near, path[route] + ("+U7" if mode == "Transfer" else "")
        if name.startswith("get") and name.endswith("Price"):
            return ("internal.exactInput" if "Input" in name else "internal.exactOutput"), "U8"
        return {
            "setup": ("-", "U1"), "tokenAddress": ("-", "U1"), "factoryAddress": ("-", "U1"),
            "addLiquidity": ("seed,Liquidity.provide", "U2"), "removeLiquidity": ("Liquidity.remove", "U2"),
            "__default__": ("swapA", "U9"), "balanceOf": ("balanceOf", "U10"),
            "totalSupply": ("totalShares", "U10"), "transfer": ("Liquidity.transfer", "U10"),
            "transferFrom": ("-", "U11"), "approve": ("-", "U11"), "allowance": ("-", "U11"),
            "name": ("-", "U1"), "symbol": ("-", "U1"), "decimals": ("-", "U1"),
        }[name]
    if pool == "curve_lp":
        if name in ("constructor", "mint", "burnFrom", "minter", "set_minter", "totalSupply"):
            return ("totalSupply" if name == "totalSupply" else "-"), "L1"
        if name in ("set_name", "name", "symbol", "decimals"):
            return ("-" if name == "set_name" else name), "L2"
        return name, "L3"
    groups = {
        "C1": "constructor coins balances",
        "C2": "A initial_A future_A initial_A_time future_A_time ramp_A stop_ramp_A",
        "C3": "get_dy get_dy_underlying exchange",
        "C4": "add_liquidity get_virtual_price calc_token_amount",
        "C5": "remove_liquidity remove_liquidity_imbalance remove_liquidity_one_coin calc_withdraw_one_coin",
        "C6": "fee admin_fee future_fee future_admin_fee admin_actions_deadline commit_new_fee apply_new_fee revert_new_parameters",
        "C7": "owner future_owner transfer_ownership_deadline commit_transfer_ownership apply_transfer_ownership revert_transfer_ownership",
        "C8": "admin_balances withdraw_admin_fees donate_admin_fees",
        "C9": "kill_me unkill_me",
    }
    analog = {"balances": "reserves", "admin_balances": "adminFees", "add_liquidity": "seed",
              "get_dy": "internal.gross", "get_dy_underlying": "internal.gross",
              "exchange": "swapAB,swapAC,swapBA,swapBC,swapCA,swapCB"}
    code, = [k for k, fields in groups.items() if name in fields.split()]
    return analog.get(name, "-"), code


def lean(abis, build):
    blobs = {"token.init": build["tokenInitKeccak"]}
    for key, variant in build["variants"].items():
        prefix = "" if key == "candidate" else key + "."
        for part in ("init", "runtime"):
            blobs[prefix + part] = variant[part + "Keccak"]
    sigs = sorted({signature(x) for abi in abis.values() for x in abi if shape(x)[0] in ("function", "event")})
    with TemporaryDirectory() as tmp:
        files = []
        for label in blobs:
            path = Path(tmp) / label
            path.write_bytes(binary(CURVE / (label + ".hex")))
            files.append("@" + str(path))
        data = json.loads(subprocess.check_output(["lake", "env", "lean", "--run", "bench/History.lean",
                                                   *sigs, *files], cwd=ROOT))
    digest = dict(zip([*sigs, *blobs], (f"0x{v:064x}" for v in data["digests"]), strict=True))
    for label, expected in blobs.items():
        assert digest[label] == expected, label
    return data["abi"], digest


def curve_counts(abi, digests, results, obs):
    counts = Counter()
    events = Counter()
    probes = Counter()
    by_topic = {digests[signature(x)]: x for x in abi if x["type"] == "event"}
    assert results["poolTransactionsPerVariant"] == len(obs) == len(results["scenarios"]) - 1
    assert results["allObservationsEqual"]
    for row in results["scenarios"][1:]:
        o = obs[row["scenario"]]
        sig, trace = o["signature"], o["trace"]
        assert sha(json.dumps(o, sort_keys=True, separators=(",", ":")).encode()) == row["observationSha256"]
        assert trace["input"][:10] == digests[sig][:10] and len(o["logs"]) == row["logs"]
        assert o["success"] == row["success"] == ("error" not in trace)
        assert trace.get("output", "0x") == row["output"]
        counts[sig, o["success"]] += 1
        for log in o["logs"]:
            if log["address"] == trace["to"]:
                event = by_topic[log["topics"][0]]
                assert len(log["topics"]) == 1 + shape(event)[3].count("1")
                events[signature(event)] += 1
    # Payload counts reconstructed from probes() and the final getter loop in curve/bench.py.
    extra = results["extraEthCalls"]
    for x in abi:
        if x.get("stateMutability") == "view":
            arg = [i["type"] for i in x["inputs"]]
            if arg == [] or arg == ["uint256"]:
                probes[signature(x)] = 3 if arg else 1
    assert sum(probes.values()) == extra["getters"]
    assert extra["balanced"] == extra["skewed"] == 3 * 2 * 6 * 2
    for name in ("get_dy", "get_dy_underlying"):
        probes[name + "(int128,int128,uint256)"] = 2 * 3 * 2 * 6
    sample = obs["exchange_0_1"]
    quote = obs["get_dy"]["trace"]["input"][10:]
    assert quote == sample["trace"]["input"][10:-64]
    assert [int(quote[i:i + 64], 16) for i in range(0, len(quote), 64)] == [0, 1, 1000 * 10**18]
    assert obs["initial_add"]["state"] == obs["get_dy"]["state"] == obs["get_dy_underlying"]["state"]
    assert sample["logs"][-1]["topics"][0] == digests["TokenExchange(address,int128,uint256,int128,uint256)"]
    assert obs["get_dy"]["state"]["wallet"][1] + 999599500 == sample["state"]["wallet"][1]
    assert int(obs["get_dy"]["trace"]["output"], 16) == 999599501
    assert int(sample["logs"][-1]["data"][-64:], 16) == 999599500
    return counts, events, probes


def lp_counts(abi, digest, obs):
    # The three fixture coins use the same code. Identify only the LP instance
    # by the pool's initial mint and count direct calls to that address.
    methods = {digest[signature(x)][:10]: signature(x) for x in abi if x["type"] == "function"}
    topics = {digest[signature(x)]: signature(x) for x in abi if x["type"] == "event"}
    lp, = [c["to"] for c in obs["initial_add"]["trace"]["calls"]
           if c["input"][:10] == digest["mint(address,uint256)"][:10]]
    calls, events = Counter(), Counter()
    for o in obs.values():
        for c in o["trace"]["calls"]:
            if c["to"] == lp:
                calls[methods[c["input"][:10]]] += 1
        for log in o["logs"]:
            if log["address"] == lp:
                events[topics[log["topics"][0]]] += 1
    return calls, events


def matrix_checks(matrix, abi):
    assert set(matrix["calls"]) == {signature(x) for x in abi if shape(x)[0] == "function"}
    assert set(matrix["events"]) == {signature(x) for x in abi if x["type"] == "event"}
    rows = [row for profile in matrix["profiles"] for row in profile["gas"].values()]
    assert len(rows) == matrix["measurements"]
    assert all(row["original"] - row["candidate"] == row["saved"] for row in rows)
    for key, total in matrix["sums"].items():
        assert sum(row[key] for row in rows) == total


def inventory(abis, current, digest, matrix, curve, obs):
    matrix_checks(matrix, abis["uniswap"])
    counts, events, probes = curve_counts(abis["curve"], digest, curve, obs)
    nested, lp_events = lp_counts(abis["curve_lp"], digest, obs)
    event_rows = [("contract", "line", "signature", "indexed", "topic0", "exact_abi", "emitted")]
    summary = [("contract", "profile", "functions", "exact_functions", "profile_functions", "events", "exact_events", "profile_events")]
    tables = {}
    for name, abi in abis.items():
        src = SOURCES[name].read_text()
        peers = {p: {shape(x) for x in current[p] if x["type"] in ("event", "function")} for p in PROFILES[name]}
        rows = [("line", "signature", "selector", "mutability", "outputs", "exact_abi", "analog", "obligation",
                 "matrix_hits", "tx_ok", "tx_fail", "extra_calls", "nested_lp")]
        for x in abi:
            kind, sig, mut, ret = shape(x)
            line = source_line(src, x)
            exact = ",".join(p for p in peers if shape(x) in peers[p]) or "-"
            if kind == "event":
                seen = {"uniswap": matrix["events"], "curve": events, "curve_lp": lp_events}[name]
                event_rows.append((name, line, sig, ret, digest[sig], exact, seen[sig]))
                continue
            key = digest[sig][:10] if kind == "function" else "-"
            analog, gap = obligation(name, x.get("name", kind))
            hit = ok = fail = extra = "-"
            if name == "uniswap":
                hit = matrix["fallback"] if kind == "fallback" else matrix["calls"][sig]
            elif name == "curve" and kind == "function":
                ok, fail, extra = counts[sig, True], counts[sig, False], probes[sig]
                assert ok + extra > 0, sig
            lp_hits = nested[sig] if name == "curve_lp" and kind == "function" else "-"
            rows.append((line, sig, key, mut, ret, exact, analog, gap, hit, ok, fail, extra, lp_hits))
        tables[name + ".tsv"] = table(rows)
        for p in peers:
            totals = []
            for kind in ("function", "event"):
                hist = {shape(x) for x in abi if shape(x)[0] == kind}
                totals.extend((len(hist), len(hist & peers[p]), sum(r[0] == kind for r in peers[p])))
            summary.append((name, p, *totals))
    return tables | {"events.tsv": table(event_rows), "coverage.tsv": table(summary)}


def code_info(data):
    return {"bytes": len(data), "sha256": sha(data)}


def measurements(abis, uni, curve, obs, build):
    summary = [("contract", "build", "runtime_bytes", "init_bytes", "deploy", "tx_ok", "tx_fail", "gas_ok", "gas_all")]
    gas = [("contract", "scenario", "signature", "ok", "original", "rewrite", "strict_ir", "guard")]
    for filename, expected in uni["upstream"]["sha256"].items():
        assert sha((UNI / "upstream" / filename).read_bytes()) == expected
    for filename, info in build["sources"].items():
        assert sha((CURVE / filename).read_bytes()) == info["sha256"]
    originals = {}
    for key, init, runtime in (("original", "upstream/exchange.txt", "original.hex"),
                              ("candidate", "creation.hex", "runtime.hex")):
        originals[key] = {"creation": code_info(binary(UNI / init)), "runtime": code_info(binary(UNI / runtime))}
        for kind, info in originals[key].items():
            assert uni[key][kind] == info
        assert sum(x[key] for x in uni["gas"].values()) == uni[key]["gas_sum"]
    for key, info in build["variants"].items():
        prefix = "" if key == "candidate" else key + "."
        for part in ("init", "runtime"):
            assert info[part + "Bytes"] == len(binary(CURVE / (prefix + part + ".hex")))
        assert info["runtimeBytes"] == curve["runtimeBytes"][key]
    for name in ("uniswap", "curve"):
        raw = read(EXP / "ir" / (name + ".gas.json"))
        guard = read(EXP / "full/curve.gas.json") if name == "curve" else None
        original, strict = raw["variants"]["original"], raw["variants"]["ir"]
        assert strict == raw["variants"]["strict"]
        for part in ("creation", "runtime"):
            for folder in ("dispatch", "ir"):
                assert strict[part] == code_info(binary(EXP / folder / (name + "." + part + ".hex")))
            if guard:
                assert guard["variants"]["certified"][part] == code_info(binary(EXP / "full" / ("curve." + part + ".hex")))
                blob = "baseline." + ("init" if part == "creation" else part) + ".hex"
                assert original[part] == code_info(binary(CURVE / blob))
            else:
                assert original[part] == originals["original"][part]
        calls = raw["calls"]
        if guard:
            ref = {x["scenario"]: x for x in curve["scenarios"][1:]}
            assert guard["variants"]["original"] == original and guard["variants"]["strict"] == strict
            assert set(guard["calls"]) == set(calls) == set(obs)
            assert curve["scenarios"][0]["baseline"] == original["deploy"]
        else:
            ref = uni["gas"]
            assert original["deploy"] == uni["original"]["deploy_gas"]
        assert set(ref) == set(calls)
        for label, row in calls.items():
            if guard:
                sig = obs[label]["signature"]
                assert row["success"] == ref[label]["success"]
                assert row["original"] == ref[label]["baseline"]
                assert all(row[k] == guard["calls"][label][k] for k in ("success", "original", "strict"))
            else:
                method = {"fallback": "__default__", "firstDeposit": "addLiquidity"}.get(label, label)
                sig, = [signature(x) for x in abis[name] if x["name"] == method]
                assert row["success"] and row["original"] == ref[label]["original"]
            assert row["strict"] == row["ir"]
            gas.append((name, label, sig, int(row["success"]), row["original"], ref[label]["candidate"],
                        row["ir"], guard["calls"][label]["certified"] if guard else "-"))
        ok = sum(x["success"] for x in calls.values())
        assert raw["receipts"] == len(calls) and raw["successes"] == ok

        def record(title, runtime, init, deploy, costs):
            good = sum(costs[k] for k, row in calls.items() if row["success"])
            summary.append((name, title, runtime, init, deploy, ok, len(calls) - ok, good, sum(costs.values())))
            return good, sum(costs.values())

        for key, data in [("original", raw), ("ir", raw)] + ([("certified", guard)] if guard else []):
            info = data["variants"][key]
            totals = record({"certified": "guard", "ir": "strict_ir"}.get(key, key), info["runtime"]["bytes"],
                            info["creation"]["bytes"], info["deploy"], {k: v[key] for k, v in data["calls"].items()})
            assert totals == (info["successfulGas"], info["totalGas"])
        if guard:
            for key in ("math", "stack", "candidate"):
                info = build["variants"][key]
                record("vyper_" + key, info["runtimeBytes"], info["initBytes"], curve["scenarios"][0][key],
                       {k: v[key] for k, v in ref.items()})
        else:
            record("Yul", originals["candidate"]["runtime"]["bytes"], originals["candidate"]["creation"]["bytes"],
                   uni["candidate"]["deploy_gas"], {k: v["candidate"] for k, v in ref.items()})
    return {"receipts.tsv": table(gas), "historical.tsv": table(summary)}


def linked(current):
    deploy = [("profile", "anvil", "init_bytes", "runtime_bytes", "pool_gas", "dependencies_gas",
               "creation_sha256", "runtime_sha256")]
    rows = [("profile", "signature", "mutability", "outputs", "success_scenario_gas")]
    for p in ("V1", "Liquidity", "Stable"):
        report = read(LINK / (p.lower() + ".json"))
        candidate, = [r for r in report["results"] if "candidate" in r["settings"]]
        with (LINK / (p.lower() + ".tsv")).open() as f:
            saved = {r["metric"]: int(r["candidate"]) for r in csv.DictReader(f, delimiter="\t")}
        assert report["profile"] == p and report["fork"] == "cancun"
        expected = {k: candidate[k] for k in ("init_bytes", "runtime_bytes")}
        for metric in ("deploy", "calls", "reverts"):
            expected.update({metric + "." + k: v for k, v in candidate[metric].items()})
        assert expected == saved
        gas = candidate["deploy"]
        deps = sum(price for asset, price in gas.items() if asset != "pool")
        deploy.append((p, report["tools"]["anvil"], candidate["init_bytes"], candidate["runtime_bytes"],
                       gas["pool"], deps, *(report["linked_sha256"][p.lower() + "." + key]
                                            for key in ("creation", "runtime"))))
        by_method = {}
        for label, price in candidate["calls"].items():
            method = label.removeprefix("large.").split(".")[0]
            by_method.setdefault("seed" if method == "reseed" else method, []).append(f"{label}={price}")
        assert set(by_method) == {x["name"] for x in current[p] if x["type"] == "function"}
        for x in current[p]:
            if x["type"] == "function":
                rows.append((p, *shape(x)[1:], ",".join(by_method[x["name"]])))
    return {"profiles.tsv": table(rows), "deploy.tsv": table(deploy)}


def replay(python):
    """Run local historical tools against scratch copies. Nothing is installed."""
    for script in ("bench.py", "matrix.py"):
        subprocess.run([sys.executable, "-B", str(UNI / script), "--check"], cwd=ROOT, check=True)
    env = dict(os.environ, PATH=str(python.parent) + os.pathsep + os.environ["PATH"],
               PYTHONDONTWRITEBYTECODE="1")
    with TemporaryDirectory() as tmp:
        dest = Path(tmp) / "curve"
        dest.mkdir()
        generated = dest.parent / "generated"
        generated.mkdir()
        shutil.copy(EXP / "generated/curve.json", generated)
        for src in [CURVE / "build.py", CURVE / "bench.py", *CURVE.glob("*.vy")]:
            shutil.copy(src, dest)
        for script in ("build.py", "bench.py"):
            subprocess.run([python, "-B", script], cwd=dest, env=env, check=True)
        for src in [*CURVE.glob("*.hex"), *CURVE.glob("*.json")]:
            assert src.read_bytes() == (dest / src.name).read_bytes(), src
        output = subprocess.check_output([python, "-B", "-c", """
from pathlib import Path
from vyper import compile_code
import json
token = compile_code(Path("CurveTokenV2.vy").read_text(), ["abi","bytecode"])
assert token["bytecode"] == Path("token.init.hex").read_text().strip()
print(json.dumps([{k:v for k,v in x.items() if k!="gas"} for x in token["abi"]]))
"""], cwd=dest)
        assert json.loads(output) == read(OUT / "curve_lp.abi.json")
        # These archived drivers overwrite gas.json beside themselves.
        for part in ("dispatch", "ir", "uniswap", "full"):
            shutil.copytree(EXP / part, Path(tmp) / part)
        for cmd in ([sys.executable, "-B", "ir/bench.py", "uniswap"],
                    [python, "-B", "ir/bench.py", "curve"], [python, "-B", "full/build.py", "--bench"]):
            subprocess.run(cmd, cwd=tmp, env=env, check=True)
        for artifact in ("ir/uniswap.gas.json", "ir/curve.gas.json", "full/curve.gas.json",
                         "full/curve.creation.hex", "full/curve.runtime.hex"):
            assert (Path(tmp) / artifact).read_bytes() == (EXP / artifact).read_bytes(), artifact


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update generated TSV files")
    parser.add_argument("--replay", type=Path, metavar="PYTHON", help="also replay using a Python with Vyper 0.2.4")
    args = parser.parse_args()
    if args.replay:
        # Preserve the venv's bin directory when the interpreter is a symlink.
        replay(args.replay.absolute())
    abis = {"uniswap": read(UNI / "upstream/uniswap_exchange.json"),
            "curve": read(CURVE / "abi.json"), "curve_lp": read(OUT / "curve_lp.abi.json")}
    uni, matrix = read(UNI / "results.json"), read(UNI / "matrix.json")
    curve, build, obs = read(CURVE / "results.json"), read(CURVE / "build.json"), read(CURVE / "observations.json")
    current, hashes = lean(abis, build)
    report = inventory(abis, current, hashes, matrix, curve, obs)
    report.update(measurements(abis, uni, curve, obs, build))
    report.update(linked(current))
    for filename, data in report.items():
        path = OUT / filename
        if args.write:
            path.write_bytes(data.encode())
        elif path.read_bytes() != data.encode():
            raise SystemExit(f"Report mismatch in {path}")
    print(report["coverage.tsv"], end="")


if __name__ == "__main__":
    main()
