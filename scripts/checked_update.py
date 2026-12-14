"""Compile or independently replay a checked method on named Nat slots."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import prove
import verify
from backend.pipeline import compile_method, layout_keys


def build():
    checked.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Update.Contract",
                    "FormalEVM.IR.Checked.Update.Json", "FormalEVM.DSL.Json"],
                   cwd=checked.ROOT, check=True)


def describe(source):
    with TemporaryDirectory(dir=checked.WORK) as folder:
        f = Path(folder) / "source.fem"
        f.write_bytes(source)
        return json.loads(subprocess.check_output(
            ["lean", "--run", "scripts/CheckedUpdateSource.lean", f], cwd=checked.ROOT,
            env=verify.environment(folder)))


def propose(details, layout=None, **options):
    block = compile_method(details, layout, **options)
    tag, labels = details["selector"], {}
    rt = checked.runtime(tag, block, labels=labels)
    init = checked.initcode(rt)
    meter = dict(zip(checked.FEES[:-1] + ("stages",),
                     (*prove.prices(rt, init), tag, len(block.pipe.links))))
    return {"creation.hex": init.hex()+"\n", "runtime.hex": rt.hex()+"\n",
            "meter.json": checked.dumps(meter), "plan.json": checked.dumps(block.bind(labels))}


def check(source, package, layout=None):
    proposal = checked.loads(package["plan.json"])
    if not isinstance(proposal, dict) or proposal.get("keys") != list(layout_keys(describe(source), layout)):
        raise ValueError("declared state layout and submitted plan disagree")
    return checked.check(source, package, update=True)


def controls(source, package):
    plan = checked.loads(package["plan.json"])
    witness = checked.update_hint(package["plan.json"])
    rt = bytes.fromhex(package["runtime.hex"])
    meter = checked.loads(package["meter.json"])
    tag, count = meter["selector"], meter["stages"]
    tests = [(source+b"!", rt, tag, count, witness), (source, rt, tag+1, count, witness),
             (source, rt, tag, count+1, witness)]
    signed = []
    if b"int128" in source:
        details = describe(source)
        # The method starts after loading all arguments. The standalone
        # reject arm is at PC 23, so each signed guard occupies seven bytes.
        start = 37 + 4 * details["arity"]
        signed = [start + 7 * i + delta for i in range(len(details["signed"])) for delta in (0, 2)]
    for pc in (0, 6, 25, 33, len(rt)-1, *signed, *(link["dest"] for link in plan["pipe"]["links"])):
        bad = bytearray(rt)
        bad[pc] ^= 1
        tests.append((source, bad, tag, count, witness))
    if len(plan["keys"]) > 1:
        plan["keys"][0] = plan["keys"][1]
    else:
        plan["keys"][0] ^= 1
    tests.append((source, rt, tag, count, checked.update_hint(checked.dumps(plan))))
    plan = checked.loads(package["plan.json"])
    plan["pipe"]["result"].append(["pop"])
    tests.append((source, rt, tag, count, checked.update_hint(checked.dumps(plan))))
    lines = ["import FormalEVM.IR.Checked.Update.Contract", checked.SETTINGS,
             "open FormalEVM.IR.Checked.Update"]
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
    parser.add_argument("--layout", type=Path, help="map all state field names to distinct 16-bit keys")
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--budget", type=int, default=12000)
    parser.add_argument("--objective", choices=("gas", "size"), default="gas")
    parser.add_argument("--iterations", type=int)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    source = args.source.read_bytes()
    layout = checked.loads(args.layout.read_text()) if args.layout else None
    build()
    if args.verify:
        package = {k:(args.verify/k).read_bytes().decode("utf-8") for k in checked.FILES}
    else:
        package = propose(describe(source), layout, optimize=not args.baseline, budget=args.budget,
                          objective=args.objective, iterations=args.iterations)
    package = check(source, package, layout)
    if args.controls:
        controls(source, package)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        for title, data in package.items():
            (args.out/title).write_text(data)
    print("Kernel replay completed.", package["meter.json"].strip())


if __name__ == "__main__":
    main()
