"""Compile a checked batch and bounded loop, or replay a proposed delivery."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import prove
import verify
from backend.prepared import compile_prepared


def build():
    checked.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Prepared.Contract",
                    "FormalEVM.IR.Checked.Prepared.Json", "FormalEVM.DSL.Json"],
                   cwd=checked.ROOT, check=True)


def describe(source):
    with TemporaryDirectory(dir=checked.WORK) as folder:
        f = Path(folder) / "source.fem"
        f.write_bytes(source)
        return json.loads(subprocess.check_output(
            ["lean", "--run", "scripts/PreparedSource.lean", f], cwd=checked.ROOT,
            env=verify.environment(folder)))


def compile_ast(details, **options):
    if details.get("kind") != "prepared":
        raise ValueError("expected a prepared expression")
    return compile_prepared(details["arity"], details["seed"], details["fixed"], details["ast"],
                            details["limit"], epsilon=details["epsilon"], **options)


def propose(details, **options):
    block = compile_ast(details, **options)
    tag = details["selector"]
    rt = checked.runtime(tag, block)
    init = checked.initcode(rt)
    meter = dict(zip(checked.fees(True), (*prove.prices(rt, init), tag, details["limit"])))
    return {"creation.hex": init.hex()+"\n", "runtime.hex": rt.hex()+"\n",
            "meter.json": checked.dumps(meter), "plan.json": checked.dumps(block.steps)}


def check(source, package):
    return checked.check(source, package, prepared=True)


def controls(source, package):
    """Test stale proof, schedule, wiring, body, countdown and ABI on actual bytes."""
    plan = checked.loads(package["plan.json"])
    witness = checked.prepared_hint(package["plan.json"])
    rt = bytes.fromhex(package["runtime.hex"])
    meter = checked.loads(package["meter.json"])
    tag, limit = meter["selector"], meter["limit"]
    tests = []
    n = (int.from_bytes(rt[14:16], "big")-4)//32
    # The two profiles agree on the header, but the loop arity is internal.
    for pc in (0, 6, 25, 33, 37+4*n, 38+4*n, len(rt)-len(plan["layout"])-5, len(rt)-1):
        bad = bytearray(rt)
        bad[pc] ^= 1
        tests.append((source, bad, tag, limit, witness))
    tests += [(source+b"!", rt, tag, limit, witness), (source, rt, tag+1, limit, witness),
              (source, rt, tag, limit+1, witness)]
    for field in ("setup", "update", "layout"):
        bad = dict(plan)
        bad[field] = bad[field] + ([63] if field == "layout" else [["pop"]])
        tests.append((source, rt, tag, limit, checked.prepared_hint(checked.dumps(bad))))
    lines = ["import FormalEVM.IR.Checked.Prepared.Contract", checked.SETTINGS,
             "open FormalEVM.IR.Checked.Prepared"]
    for raw, code, t, l, p in tests:
        lines.append(f"example : validates {list(raw)} {list(code)} {t} {l} {p} = false := by decide +kernel")
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        f = Path(tmp) / "Controls.lean"
        f.write_text("\n".join(lines) + "\n")
        subprocess.run(["lean", "--trust=0", f], cwd=checked.ROOT, env=verify.environment(tmp), check=True)
    print(f"Rejected {len(tests)} substituted claims in the kernel.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--verify", type=Path)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--budget", type=int, default=12000)
    parser.add_argument("--objective", choices=("gas", "size"), default="gas")
    parser.add_argument("--iterations", type=int, help="predicted successful updates for schedule scoring")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    source = args.source.read_bytes()
    build()
    if args.verify:
        package = {k:(args.verify/k).read_bytes().decode("utf-8") for k in checked.FILES}
    else:
        package = propose(describe(source), optimize=not args.baseline, budget=args.budget,
                          objective=args.objective, iterations=args.iterations)
    package = check(source, package)
    if args.controls:
        controls(source, package)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        for title, data in package.items():
            (args.out/title).write_text(data)
    print("Kernel replay completed.", package["meter.json"].strip())


if __name__ == "__main__":
    main()
