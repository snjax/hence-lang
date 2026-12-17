"""Replay one interleaved LiquidityMarket + three Token deployments on Cancun."""
import argparse
import csv
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import liquidity_compilers as liq
import token_compilers as tok
from fixed_profile import RESULTS, SOURCES, digest
from measured_compilers import add_references, alternatives, tsv
from run import chain, check_gas_schedule, hexfile, toolchain
from scenario import signature
from token_scope_fixture import ScopeTrace

# fixed_project imports scripts/fem.py, which shares a name with bench/fem.py.
sys.path.insert(0, str(liq.ROOT / "scripts"))
import fixed_project
import fixed_pair_scope
sys.path.pop(0)

EXAMPLES = liq.ROOT / "examples/fixed"
OUT = RESULTS / "project_market"
PARTS = ("client", "provider1")
ROLES = ("coinX", "coinY", "shares", "market")
GROUPS = ("deployMarket", "deployToken", "market", "direct")


def code(path):
    return tuple(hexfile(path / (k+".hex")) for k in ("creation", "runtime"))


def fingerprints(image):
    return {k: {"bytes": len(b), "sha256": digest(b)}
            for k, b in zip(("creation", "runtime"), image, strict=True)}


def project(name, path):
    source = EXAMPLES / (name+".json")
    plan = fixed_project.read(source)
    assert plan.roles == dict.fromkeys(ROLES[:3], "provider1") and plan.requests is None
    assert plan.peer_requests == fixed_pair_scope.read(EXAMPLES / "LiquidityInterleave.scope.json")
    return checked_images(path, plan, liq.MARKET)


def checked_images(path, plan, profile):
    info = json.loads((path / "project.json").read_bytes())
    assert info["trust"] == "native" and info["roles"] == plan.roles
    assert info.get("compilerOptions", {}) == plan.profiles, f"{path} does not match compiler options"
    expected = fixed_project.obligations(plan.rules, plan.requests, plan.peer_requests)
    assert {key: info[key] for key in expected} == json.loads(json.dumps(expected))
    report = json.loads((path / "Linked.lean.trust.json").read_bytes())
    assert report["policy"] == "native" and report["theorem"] == "FormalEVM.Request.delivered"
    assert all(row["provider"] == "native_decide" for row in report["additional"])
    assert report["sourceProofSHA256"] == digest((path / "Linked.lean").read_bytes())
    paths = tuple(path / part for part in PARTS)
    for part, folder, src in zip(PARTS, paths, plan.paths, strict=True):
        assert info["images"][part] == dict(contract=src.stem, sourceSHA256=digest(src.read_bytes()),
                                          **fingerprints(code(folder)))
    abi = tuple(json.loads((folder / "abi.json").read_bytes()) for folder in paths)
    liq.surface(abi[0], profile)
    tok.check_abi(abi[1])
    return paths, abi, info


def selected():
    """Select whole images from existing, independent single-contract results."""
    def table(folder):
        with (folder / "settings.tsv").open() as f:
            return list(csv.DictReader(f, delimiter="\t"))
    tables = (table(liq.MARKET.out), table(tok.OUT / "strict"))
    choices = {}
    for tool in ("solc", "solar", "lithe"):
        for goal in ("deploy", "calls", "total"):
            pair = tuple(min((r for r in rows if r["setting"].startswith(tool+"/")),
                             key=lambda r: int(r[goal]))["setting"] for rows in tables)
            choices.setdefault(pair, []).append(goal)
    return choices


def references(paths, abis, choices, sources):
    refs = {ext: alternatives((SOURCES / f"LiquidityMarket.{ext}").read_text(), ext == "sol", True)
            for ext in ("sol", "lithe")}
    results = []
    with chain.anvil() as rpc:
        for i, (name, variants, check) in enumerate((
            ("LiquidityMarket", refs, lambda abi: liq.surface(abi, liq.MARKET)),
            ("Token", tok.references(strict=True), tok.check_abi),
        )):
            ids = {signature(e): rpc.keccak(signature(e).encode())[2:10]
                   for e in abis[i] if e["type"] == "function"}
            images = {code(paths[i]): ["fixed"]} if paths is not None else {}
            wanted = {pair[i].split("/")[-1] for pair in choices}
            variants = {ext: {k: v for k, v in items.items() if k in wanted}
                        for ext, items in variants.items()}
            sources[name] = {}
            add_references(name, variants, ids, check, {"sources": sources[name]}, images,
                           fixed=paths is not None)
            results.append({key: image for image, keys in images.items() for key in keys})
    return results


def frame(call):
    assert not call.get("calls"), "the token must be a leaf"
    return {k: call[k] for k in ("type", "from", "to", "input")} | dict(
        value=int(call.get("value", "0x0"), 16), output=call.get("output", "0x"), error=call.get("error"))


class History:
    """Bill only top-level receipts. Child traces and state reads are comparison data."""
    def __init__(self, rpc, paths, abis, *, roles=ROLES):
        self.rpc = rpc
        self.deployment_roles = roles
        self.client = roles[-1]
        self.market, self.token = map(code, paths)
        self.methods = {rpc.keccak(signature(e).encode())[:10]: e["name"]
                        for abi in abis for e in abi if e["type"] == "function"}
        self.roles = {}
        self.steps, self.gas, self.reads = [], [], []

    def __getattr__(self, key):
        return getattr(self.rpc, key)

    def check(self, queries, label):
        self.rpc.check(queries, label)
        self.reads.extend((len(self.steps), *q) for q in queries)

    def send(self, tx):
        receipt = self.rpc.send(tx)
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        children = [frame(c) for c in trace.pop("calls", [])]
        row = frame(trace)
        if tx.get("accessList", []) != []:
            mined = self.rpc.call("eth_getTransactionByHash", receipt["transactionHash"])
            row["accessList"] = mined["accessList"]
            assert row["accessList"] == tx["accessList"]
        assert row["from"] == tx["from"] and row["input"] == tx["data"]
        if "to" not in tx:
            role = self.deployment_roles[len(self.roles)]
            init, runtime = self.market if role == self.client else self.token
            assert row["type"] == "CREATE" and row["to"] == receipt["contractAddress"]
            assert row["output"] == "0x"+runtime.hex() and row["input"].startswith("0x"+init.hex())
            self.roles[row["to"]] = role
            # Init and runtime differ by design. Retain the actual ABI arguments.
            row.update(input="0x"+row["input"][2+2*len(init):], output="runtime")
            group = "deployMarket" if role == self.client else "deployToken"
            method = "constructor"
        else:
            assert row["type"] == "CALL" and row["to"] == tx["to"]
            role = self.roles[tx["to"]]
            group = "market" if role == self.client else "direct"
            method = self.methods[row["input"][:10]]
        ok = receipt["status"] == "0x1"
        assert ok == (row["error"] is None)
        self.steps.append(dict(index=len(self.steps)+1, group=group, role=role, method=method, ok=ok,
                               gasLimit=int(tx["gas"], 16), **row, logs=chain.logs(receipt), children=children))
        self.gas.append(int(receipt["gasUsed"], 16))
        return receipt


def replay(paths, abis):
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        history = History(rpc, paths, abis)
        traced = ScopeTrace(history, *paths, "LiquidityMarket", "LiquidityInterleave", False, direct_pulls=True)
        with redirect_stdout(StringIO()):
            liq.market.exercise(traced, *paths, interleave=True, history_only=True)
            traced.fixtures(EXAMPLES, False)
        assert tuple(history.roles.values()) == ROLES and history.reads
        return history


def measure(market, profiled, compact, shared=None, guided=None):
    metadata = dict(versions=toolchain.activate(), hardfork="Cancun", projects={}, sources={}, images={})
    files = ("Market.json", "MarketProfiled.json", "MarketCompact.json", "LiquidityMarket.peers.rules",
             "LiquidityInterleave.scope.json")
    if shared is not None:
        files += ("MarketShared.json",)
    if guided is not None:
        files += ("MarketGuided.json",)
    metadata["sources"]["project"] = {file: digest((EXAMPLES / file).read_bytes()) for file in files}
    settings = [["image", "client", "token", *GROUPS, "deploy", "calls", "total"]]
    columns = {}
    baseline = None

    def run(label, config, paths):
        nonlocal baseline
        h = replay(paths, abis)
        if baseline is None:
            baseline = h
        else:
            for step, actual in zip(baseline.steps, h.steps, strict=True):
                assert step == actual, (label, step, actual)
            assert h.reads == baseline.reads, label
        totals = [sum(gas for row, gas in zip(h.steps, h.gas, strict=True) if row["group"] == group)
                  for group in GROUPS]
        assert sum(totals) == sum(h.gas)
        settings.append([label, *config, *totals, sum(totals[:2]), sum(totals[2:]), sum(h.gas)])
        columns[label] = h.gas
        metadata["images"][label] = {k: fingerprints(code(d)) for k, d in zip(PARTS, paths, strict=True)}

    fixed, abis, metadata["projects"]["Market"] = project("Market", market)
    optimized, second, metadata["projects"]["MarketProfiled"] = project("MarketProfiled", profiled)
    short, third, metadata["projects"]["MarketCompact"] = project("MarketCompact", compact)
    assert abis == second == third and code(fixed[0]) == code(optimized[0])
    run("Market", ("fixed", "fixed"), fixed)
    run("MarketProfiled", ("fixed", "fixed/profiled"), optimized)
    run("MarketCompact", ("fixed/compact", "fixed/compact"), short)
    if shared is not None:
        joined, fourth, metadata["projects"]["MarketShared"] = project("MarketShared", shared)
        assert abis == fourth and code(joined[1]) == code(short[1])
        run("MarketShared", ("fixed/shared", "fixed/compact"), joined)
    if guided is not None:
        paths, final, info = project("MarketGuided", guided)
        assert abis == final
        assert info["history"]["sha256"] == digest((OUT / "history.jsonl").read_bytes())
        assert b"Batch.PairScope.Contains " in (guided / "Linked.lean").read_bytes()
        metadata["projects"]["MarketGuided"] = info
        run("MarketGuided", ("fixed/guided", "fixed/guided"), paths)
    choices = selected()
    images = references(fixed, abis, choices, metadata["sources"])
    with TemporaryDirectory() as tmp:
        paths = tuple(Path(tmp) / part for part in PARTS)
        for dest, abi in zip(paths, abis, strict=True):
            dest.mkdir()
            # The fixture reads a canonical ABI. add_references already checked
            # the actual independently compiled ABI and selector IDs.
            (dest / "abi.json").write_text(json.dumps(abi))
        for pair, goals in choices.items():
            for key, variants, dest in zip(pair, images, paths, strict=True):
                for part, blob in zip(("creation", "runtime"), variants[key], strict=True):
                    (dest / (part+".hex")).write_text(blob.hex())
            run(pair[0].split("/")[0]+"-"+("-".join(goals)), pair, paths)

    keys = ("index", "group", "role", "method", "ok")
    rows = [[*keys, "children", "logs", *columns]]
    for step, costs in zip(baseline.steps, zip(*columns.values(), strict=True), strict=True):
        rows.append([*(step[key] for key in keys), len(step["children"]), len(step["logs"]), *costs])
    metadata["stateChecks"] = dict(count=len(baseline.reads), sha256=digest(json.dumps(
        baseline.reads, sort_keys=True, separators=(",", ":")).encode()))
    return {"settings.tsv": tsv(settings), "gas.tsv": tsv(rows),
            "history.jsonl": "".join(json.dumps(step, sort_keys=True, separators=(",", ":"))+"\n"
                                     for step in baseline.steps),
            "inputs.json": json.dumps(metadata, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("market", type=Path)
    parser.add_argument("profiled", type=Path)
    parser.add_argument("compact", type=Path)
    parser.add_argument("--shared", type=Path, help="also measure MarketShared and record a separate comparison")
    parser.add_argument("--guided", type=Path, help="measure forecasts learned from the same workload")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    if args.guided and not args.shared:
        parser.error("--guided requires --shared for the control with identical optimizations")
    tables = measure(args.market, args.profiled, args.compact, args.shared, args.guided)
    folder = OUT / "guided" if args.guided else OUT / "shared" if args.shared else OUT
    print(tables["settings.tsv"], end="")
    for name, text in tables.items():
        if args.shared is not None and name == "history.jsonl":
            assert (OUT / name).read_bytes() == text.encode(), "optimization changed the baseline history"
            continue
        if args.write:
            folder.mkdir(parents=True, exist_ok=True)
            (folder / name).write_text(text)
        if args.check:
            assert (folder / name).read_bytes() == text.encode(), f"{name} differs"


if __name__ == "__main__":
    main()
