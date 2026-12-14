"""Recover raw workloads and check optimizer predictions against recorded Cancun receipts."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import inventory as compiler
import inventory_profile as profile


def check(path, winner=False):
    item = json.loads(path.read_bytes())
    parsed = {k: v for k, v in item["plan"].items()
              if k not in ("order", "router", "layout", "offsets", "fail", "derived", "kept")}
    history = item["history"]
    workload = {"calls": [dict(data=m["data"], value=m["value"]) for m in history]}
    plan = item["plan"]
    layout = plan["layout"]
    if winner:
        prop, report = profile.choose(parsed, workload, compiler.assemble)
        print(json.dumps(report, sort_keys=True))
    else:
        prop = compiler.assemble(parsed, plan["order"], plan["router"], plan.get("kept"),
                                 plan.get("derived"), first=min(layout, key=layout.get, default=None))
    rebuilt, init, rt = prop
    assert rebuilt == plan, path
    candidate, = (r for r in item["rows"] if r["settings"] == ["candidate"])
    assert sha256(init).hexdigest() == candidate["creation"]
    assert sha256(rt).hexdigest() == candidate["runtime"]
    metrics = candidate["metrics"]
    keys = ["deploy"] + [m["group"]+"."+m["tag"] for m in history]
    costs = profile.estimate(prop, profile.transactions(parsed, workload))
    for key, cost in zip(keys, costs, strict=True):
        assert cost == metrics[key], (path, key, cost, metrics[key])
    assert sum(costs) == metrics["total.deploy+calls"]
    print(path.name, len(costs), "receipts", sum(costs), "gas")
    return workload


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("records", type=Path, nargs="+")
    cli.add_argument("--output", type=Path, help="export the raw calldata profile of one benchmark")
    cli.add_argument("--winner", action="store_true", help="repeat layout and ordering search")
    args = cli.parse_args()
    if args.output and len(args.records) != 1:
        cli.error("Choose one record for --output")
    for record in args.records:
        work = check(record, args.winner)
        if args.output:
            args.output.write_text(json.dumps(work, indent=2)+"\n")
