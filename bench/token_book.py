"""Compare a verified Token.hence deployment with pinned Cancun call histories."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.extend([str(ROOT / "scripts"), str(ROOT)])
import token_mixed as mixed

bench = mixed.bench
SOURCE = ROOT / "examples/fixed/Token.hence"


def receipt_steps(actor, history, used):
    """Use the same Cancun envelope as token_compilers.deploy and replay."""
    from project_market_replay import replay

    def step(kind, sender, target, data, limit, value, ok, output, logs, gas):
        tx = {"type": kind, "role": "token", "from": replay._hex(sender, 20), "to": replay._hex(target, 20),
              "input": data, "value": value, "gasLimit": limit, "output": output,
              "error": None if ok else "execution reverted", "logs": logs, "children": []}
        return replay._transaction(tx, {"token": 0}, gas)

    steps = [step("CREATE", actor, history[0][0]["to"], "0x" + bench.word(bench.SUPPLY),
                  1_000_000, 0, True, "runtime", [], used[0])]
    for (tx, ok, output, logs), gas in zip(history, used[1:], strict=True):
        steps.append(step("CALL", tx["from"], tx["to"], tx["data"], int(tx["gas"], 16),
                          tx["value"], ok, output, logs, gas))
    return steps


def proof(actor, history, costs, images, table, *, primary="hence"):
    """One shared workload. Every whole image has its own per-transaction prices."""
    import project_market_replay as pr
    count = 1 + len(history)
    steps = receipt_steps(actor, history, costs[:count])
    rows = []
    for key in images:
        used = costs[:count] if key == primary else [int(r[key]) for r in table[:count]]
        totals = (used[0], sum(used[1:]), sum(used))
        rows.append(pr.Case(key, totals, {}, pr.Receipts(steps, used), None, ()))
    return pr.receipt_proof(rows, lambda c: [images[c.label]])


def reference_tables():
    tables = {"strict": mixed.data("gas.tsv")}
    with (mixed.OUT / "positive.tsv").open() as src:
        tables["positive"] = list(csv.DictReader(src, delimiter="\t"))
    return tables


def histories(init, runtime, abi, pinned, tables, *, constructor_suffix, strict=True):
    """Run each image against the frozen inputs, outcomes, logs and state checks.

    With strict, an update must also reach a write in a static call before it can fail otherwise."""
    for name, cases in (("strict", bench.workload), ("positive", mixed.positive)):
        with bench.chain.anvil() as rpc:
            bench.check_gas_schedule(rpc)
            actor = rpc.call("eth_accounts")[0]
            rows, costs, history = bench.replay(rpc, init, runtime, abi, strict, cases=cases,
                                                constructor_suffix=constructor_suffix)
        steps = list(zip(rows, costs, strict=True))
        bench.tally(rows, costs, history)
        digest = bench.digest(json.dumps(history, sort_keys=True).encode())
        assert digest == pinned["histories"][name] and len(history) == 47
        requests = mixed.profiles.REQUESTS if name == "strict" else mixed.OUT / "positive.json"
        assert bench.requests_json(history).encode() == requests.read_bytes()
        assert rows == [[r[k] for k in ("case", "method", "status")] for r in tables[name]]
        yield name, actor, history, costs, digest, steps


def alpha(out, strict, pinned, image, label):
    """Replay the frozen alpha image on both histories without retuning it."""
    import project_market_replay as pr
    out.mkdir(parents=True, exist_ok=False)
    assert bench.toolchain.activate() == strict["tools"] and strict["strict_static"]
    assert pinned["histories"]["strict"] == strict["history_sha256"]
    assert str(bench.SUPPLY) == strict["supply"]
    tables = reference_tables()
    pr.lake_build.build("Hence.IR.Auto.Batch.ProjectReplay")
    series = histories(*image, strict["abi"], pinned, tables, constructor_suffix=True)
    for name, actor, history, costs, _, steps in series:
        if name == "strict":
            assert costs == [int(r[label]) for r in tables[name]]
        else:
            # The alpha release did not price v00 on Positive. Keep its original tables intact.
            rows = [["case", "method", "status", label], *([*row, gas] for row, gas in steps)]
            with (out / "positive.tsv").open("x") as dest:
                dest.write(bench.tsv(rows))
        pr.check(out / (name + ".lean"),
                 proof(actor, history, costs, {label: image}, [], primary=label))


def measure(folder, *, references=False, lean=None):
    """Verify the complete package. Price the identical bytes on both workloads."""
    inputs = json.loads((mixed.profiles.STRICT / "inputs.json").read_bytes())
    pinned = json.loads((mixed.OUT / "inputs.json").read_bytes())
    assert inputs["strict_static"] and pinned["histories"]["strict"] == inputs["history_sha256"]
    assert bench.toolchain.activate() == inputs["tools"]
    snapshot = {f.name: f.read_bytes() for f in folder.iterdir() if f.is_file()}
    source = SOURCE.read_bytes()
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "verify", str(SOURCE),
                    str(folder.resolve()), "--trust", "native"], cwd=ROOT, check=True, stdout=sys.stderr)
    if source != SOURCE.read_bytes() or snapshot != {f.name: f.read_bytes() for f in folder.iterdir() if f.is_file()}:
        raise ValueError("source or package changed during verification")
    init, runtime = (bytes.fromhex(snapshot[k + ".hex"].decode()) for k in ("creation", "runtime"))
    abi = json.loads(snapshot["abi.json"])
    bench.check_abi(abi)
    report = dict(source_sha256=bench.digest(source), creation_sha256=bench.digest(init),
                  runtime_sha256=bench.digest(runtime), creation_bytes=len(init), runtime_bytes=len(runtime),
                  trust_sha256=bench.digest(snapshot["trust.json"]),
                  assumptions=json.loads(snapshot["assumptions.json"])["requires"], workloads={})
    tables = reference_tables()
    images = {"hence": (init, runtime)}
    receipts = [["history", "case", "method", "status", "gas"]]
    if lean is not None:
        import project_market_replay as pr
        lean.mkdir(parents=True, exist_ok=False)
        pr.lake_build.build("Hence.IR.Auto.Batch.ProjectReplay", stdout=sys.stderr)
    if references or lean is not None:
        from contextlib import redirect_stdout
        with redirect_stdout(sys.stderr):
            for key, series in mixed.references(inputs, capture=images):
                for name, item in series.items():
                    assert item["history"] == pinned["histories"][name]
                    assert item["costs"] == [int(row[key]) for row in tables[name]]
    series = histories(init, runtime, abi, pinned, tables, constructor_suffix=False)
    for name, actor, history, costs, digest, steps in series:
        receipts.extend([name, *row, gas] for row, gas in steps)
        if lean is not None:
            pr.check(lean / (name + ".lean"), proof(actor, history, costs, images, tables[name]))
        best = {}
        for label in mixed.data("settings.tsv"):
            key = label["image"]
            if key == "v00":
                continue
            family = label["setting"].split("/")[0]
            minima = best.setdefault(family, {})
            for metric, index in (("deployment", 0), ("calls", -2), ("total", -1)):
                gas = int(tables[name][index][key])
                if metric not in minima or gas < minima[metric]["gas"]:
                    minima[metric] = dict(image=key, gas=gas, hence_minus_best=costs[index]-gas)
        report["workloads"][name] = dict(history_sha256=digest, deployment=costs[0], success=costs[-4],
                                         revert=costs[-3], calls=costs[-2], total=costs[-1], competitors=best)
    if lean is not None:
        with (lean / "receipts.tsv").open("x") as out:
            out.write(bench.tsv(receipts))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--references", action="store_true", help="recompile and replay every reference image")
    parser.add_argument("--lean", type=Path, help="also replay all images in Lean into a new directory (implies --references)")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    print(json.dumps(measure(args.package, references=args.references, lean=args.lean), indent=2, sort_keys=True))
