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


def measure(folder, *, references=False):
    """Verify the complete package. Price the identical bytes on both workloads."""
    inputs = json.loads((mixed.profiles.STRICT / "inputs.json").read_bytes())
    pinned = json.loads((mixed.OUT / "inputs.json").read_bytes())
    assert inputs["strict_static"] and pinned["histories"]["strict"] == inputs["history_sha256"]
    assert bench.toolchain.activate() == inputs["tools"]
    snapshot = {f.name: f.read_bytes() for f in folder.iterdir() if f.is_file()}
    source = SOURCE.read_bytes()
    subprocess.run([sys.executable, "-B", "scripts/hence.py", "verify", str(SOURCE),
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
    tables = {"strict": mixed.data("gas.tsv")}
    with (mixed.OUT / "positive.tsv").open() as src:
        tables["positive"] = list(csv.DictReader(src, delimiter="\t"))
    if references:
        from contextlib import redirect_stdout
        with redirect_stdout(sys.stderr):
            for key, series in mixed.references(inputs):
                for name, item in series.items():
                    assert item["history"] == pinned["histories"][name]
                    assert item["costs"] == [int(row[key]) for row in tables[name]]
    for name, cases in (("strict", bench.workload), ("positive", mixed.positive)):
        with bench.chain.anvil() as rpc:
            bench.check_gas_schedule(rpc)
            rows, costs, history = bench.replay(rpc, init, runtime, abi, True, cases=cases, constructor_suffix=False)
        bench.tally(rows, costs, history)
        digest = bench.digest(json.dumps(history, sort_keys=True).encode())
        assert digest == pinned["histories"][name] and len(history) == 47
        assert rows == [[r[k] for k in ("case", "method", "status")] for r in tables[name]]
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
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--references", action="store_true", help="recompile and replay every reference image")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    print(json.dumps(measure(args.package, references=args.references), indent=2, sort_keys=True))
