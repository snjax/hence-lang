"""Specialize one checked source method in a live multi-method image.

The proof covers the runtime table and get_dy, starting from PC 0. It makes
no claim about unrelated bodies, event emission or creation.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import checked_update
import verify
from backend import bucket, checked_bucket, generate, pipeline, regions, three_pool

FILES = ("runtime.hex", "plan.json", "Certificate.lean", "abi.json")


def build():
    checked.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Update.Gated",
                    "FormalEVM.IR.Checked.Update.Json", "FormalEVM.IR.Checked.Gates",
                    "FormalEVM.IR.Checked.Dispatch", "FormalEVM.DSL.Fixed.Json",
                    "FormalEVM.DSL.ThreePool.Contract", "FormalEVM.Examples.ThreePoolRouter"],
                   cwd=checked.ROOT, check=True)


def propose(details, layout, **options):
    rt, plan = checked_bucket.three_pool(details, layout, **options)
    return {"runtime.hex":rt.hex()+"\n", "plan.json":checked.dumps(plan)}


def documents(source, layout, package):
    fields = checked.loads(package["plan.json"])
    if not isinstance(fields, dict) or set(fields) != {"mode", "pcs", "reply", "plan"}:
        raise ValueError("expected a bucket mode, method offsets, return PC and plan")
    mode, pcs, ret = fields["mode"], fields["pcs"], fields["reply"]
    if type(mode) not in (int, str) or mode not in bucket.MODES:
        raise ValueError("invalid bucket mode")
    methods, _ = three_pool.catalogue()
    if not isinstance(pcs, list) or len(pcs) != len(methods):
        raise ValueError("expected a PC for each method")
    rt = bytes.fromhex(package["runtime.hex"])
    if not 0 < len(rt) <= 24576 or not all(type(pc) is int and 0 <= pc < len(rt) for pc in pcs+[ret]):
        raise ValueError("invalid runtime or offsets")
    plan = checked.update_hint(checked.dumps(fields["plan"]))
    keys = list(pipeline.layout_keys(checked_update.describe(source), layout))
    if fields["plan"]["keys"] != keys:
        raise ValueError("unapproved storage layout")
    index = list(methods).index("get_dy")
    target = f"⟨{methods['get_dy'][0]}, {pcs[index]}⟩"
    key = f".divisor {mode}" if type(mode) is int else "."+mode
    rows = ",\n    ".join(f"⟨{tag}, {pc}⟩" for pc,(tag,_,_) in zip(pcs,methods.values()))
    imports = """import FormalEVM.IR.Checked.Update.Gated
import FormalEVM.DSL.ThreePool.Contract
"""
    data = f"""open EVM IR DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

{regions.image(rt, 0)}
def raw : List Nat := {list(source)}
def plan : Checked.Update.Plan := {plan}
def route : Bucket.Plan := {{
  mode := {key}
  methods := [
    {rows}]
  fallback := none }}
"""
    goal = f"""Checked.Update.Gated.Certified raw code DSL.ThreePool.abi.methods
    plan route {target} {ret}"""
    cert = imports + "import FormalEVM.IR.Checked.Gates\nimport FormalEVM.IR.Checked.Dispatch\nimport FormalEVM.Examples.ThreePoolRouter\nnamespace FormalEVM.Certificate\n" + data + f"""
theorem destinations : EVM.jumpdests code = {generate.jumpdests(rt)} := by decide +kernel

{bucket.fixed_entry(methods, pcs, "ThreePool")}

theorem certified : {goal} :=
  Checked.Update.Gated.certify entries (by decide +kernel)
end FormalEVM.Certificate
"""
    expected = imports + "import FormalEVM.DSL.Fixed.Json\nnamespace FormalEVM.Request\n" + data + f"""
def Delivery : Prop := {goal}
#eval IO.println ("ABI " ++ DSL.ThreePool.abi.json.compress)
end FormalEVM.Request
"""
    binding = """import Expected
import Certificate
namespace FormalEVM.Request
theorem delivered : Delivery := FormalEVM.Certificate.certified
#print axioms delivered
end FormalEVM.Request
"""
    return cert, expected, binding


def controls(folder, package):
    """Check negative claims against the same request after independent replay."""
    fields = checked.loads(package["plan.json"])
    methods, _ = three_pool.catalogue()
    tag = methods["get_dy"][0]
    pc, ret = fields["pcs"][list(methods).index("get_dy")], fields["reply"]
    # The first 11 bytes are the nonpayable fixed-size guard. The reply
    # literal follows it. These mutations should fail before the solver.
    invalid = [("code", ret + 1), (f"(code.set {pc} 0)", ret),
               (f"(code.set {pc+11} 0)", ret)]
    validate = "Checked.Update.Gated.validates"
    lines = ["import Expected", checked.SETTINGS, "namespace FormalEVM.Request", "open IR",
             "example : GatedBucket.check (code.set 1 0) route = false := by decide +kernel"]
    for code, r in invalid:
        lines.append(f"example : {validate} raw {code} DSL.ThreePool.abi.methods "
                     f"plan route ⟨{tag},{pc}⟩ {r} = false := by decide +kernel")
    lines += ["end FormalEVM.Request", ""]
    test = folder / "Controls.lean"
    test.write_text("\n".join(lines))
    subprocess.run(["lean", "--trust=0", test], check=True, cwd=checked.ROOT,
                   env=verify.environment(folder))
    print("Kernel rejected four changes to the transient guard, method entry and return.")


def check(source, layout, package, *, negative=False):
    cert, expected, binding = documents(source, layout, package)
    if package.get("Certificate.lean", cert) != cert:
        raise ValueError("certificate differs from the reconstructed proof")
    package = dict(package, **{"Certificate.lean":cert})
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        package["abi.json"] = verify.replay(package, Path(tmp), expected, binding)
        if negative:
            controls(Path(tmp), package)
    return package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--layout", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--verify", type=Path)
    parser.add_argument("--objective", choices=("gas", "size"), default="gas")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    source = args.source.read_bytes()
    layout = checked.loads(args.layout.read_text())
    build()
    if args.verify:
        package = {k:(args.verify/k).read_bytes().decode("utf-8") for k in FILES}
    else:
        package = propose(checked_update.describe(source), layout, objective=args.objective)
    package = check(source, layout, package, negative=args.controls)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        for k,v in package.items():
            (args.out/k).write_text(v)
    print("Kernel replay passed for the table and get_dy in", len(bytes.fromhex(package["runtime.hex"])), "bytes.")


if __name__ == "__main__":
    main()
