"""Compile a pipeline of checked iterations, or replay a proposed delivery."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import prove
import verify
from backend.pipeline import compile_pipeline


def build():
    checked.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Pipeline.Contract",
                    "FormalEVM.IR.Checked.Pipeline.Json", "FormalEVM.DSL.Json"],
                   cwd=checked.ROOT, check=True)


def describe(source):
    with TemporaryDirectory(dir=checked.WORK) as folder:
        f = Path(folder) / "source.fem"
        f.write_bytes(source)
        return json.loads(subprocess.check_output(
            ["lean", "--run", "scripts/PipelineSource.lean", f], cwd=checked.ROOT,
            env=verify.environment(folder)))


def compile_ast(details, **options):
    if details.get("kind") != "pipeline":
        raise ValueError("expected a checked pipeline")
    return compile_pipeline(details["arity"], details["stages"], details["ast"], **options)


def propose(details, **options):
    block = compile_ast(details, **options)
    tag, labels = details["selector"], {}
    rt = checked.runtime(tag, block, labels=labels)
    init = checked.initcode(rt)
    meter = dict(zip(checked.FEES[:-1] + ("stages",),
                     (*prove.prices(rt, init), tag, len(block.links))))
    return {"creation.hex": init.hex()+"\n", "runtime.hex": rt.hex()+"\n",
            "meter.json": checked.dumps(meter), "plan.json": checked.dumps(block.bind(labels).steps)}


def check(source, package):
    return checked.check(source, package, pipeline=True)


def controls(source, package):
    """Invalidate independently the source, stage count, continuations and result."""
    plan = checked.loads(package["plan.json"])
    witness = checked.pipeline_hint(package["plan.json"])
    rt = bytes.fromhex(package["runtime.hex"])
    meter = checked.loads(package["meter.json"])
    tag, count = meter["selector"], meter["stages"]
    tests = [(source+b"!", rt, tag, count, witness), (source, rt, tag+1, count, witness),
             (source, rt, tag, count+1, witness)]
    for pc in (0, 6, 25, 33, len(rt)-1, *(link["dest"] for link in plan["links"])):
        bad = bytearray(rt)
        bad[pc] ^= 1
        tests.append((source, bad, tag, count, witness))
    for i in range(count):
        for field in ("setup", "update", "layout", "dest"):
            bad = checked.loads(package["plan.json"])
            link = bad["links"][i]
            if field == "dest":
                link["dest"] += 1
            else:
                link["plan"][field].append(63 if field == "layout" else ["pop"])
            tests.append((source, rt, tag, count, checked.pipeline_hint(checked.dumps(bad))))
    plan["result"].append(["pop"])
    tests.append((source, rt, tag, count, checked.pipeline_hint(checked.dumps(plan))))
    lines = ["import FormalEVM.IR.Checked.Pipeline.Contract", checked.SETTINGS,
             "open FormalEVM.IR.Checked.Pipeline"]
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
