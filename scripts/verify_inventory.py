"""Check an inventory package from approved source, literal images and layout hints."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from verify_fixed import ALLOWED, ROOT, run, unique

WORK = ROOT / ".work"
FILES = ("source.fem", "abi.json", "plan.json", "runtime.hex", "creation.hex", "InventoryBundle.lean")


def obj(x):
    return (json.dumps(x, sort_keys=True, indent=2) + "\n").encode()


def parse(raw):
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "FormalEVM.Proof.Inventory.Json")
    with TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp) / "source.fem"
        path.write_bytes(raw)
        plan = json.loads(run(ROOT, "env", "lean", "--run", "scripts/Inventory.lean", str(path)))
    if "error" in plan:
        raise ValueError(plan["error"])
    return plan


def literal(package, file, limit):
    s = (package / file).read_bytes()
    if len(s) > 3 + 2 * limit or not re.fullmatch(rb"0x(?:[0-9a-f]{2})+\n", s):
        raise ValueError(f"Invalid {file}")
    return bytes.fromhex(s[2:-1].decode("ascii"))


def name(s):
    if not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", s):
        raise ValueError("Invalid identifier")
    return json.dumps(s)


def nat(n):
    if type(n) is not int or not 0 <= n < 2**256:
        raise ValueError("Invalid natural literal")
    return str(n)


def seq(rows):
    return "[" + ", ".join(rows) + "]"


def pairs(rows):
    return seq(f"({name(key)}, {nat(n)})" for key, n in rows)


def entry(m):
    fields = [name(m["src"])]
    if m["op"] == "move":
        fields.append(name(m["dst"]))
    elif m["op"] != "read":
        raise ValueError("Unknown operation")
    return f'⟨{name(m["name"])}, .{m["op"]} {" ".join(fields)}⟩'


def certificate(raw, plan, creation, runtime):
    methods = {m["name"]: entry(m) for m in plan["methods"]}
    rows = seq(methods[k] for k in plan["order"])
    fail = nat(plan["fail"])
    rep = "direct scheme slot"
    if plan["router"] == "standard":
        module, theorem = "Certificate", "standard"
        table = f"Table := ⟨{rows}, target, {fail}⟩"
    elif plan["router"] == "constant":
        module, theorem = "Constant", "Constant.compact"
        method, = plan["order"]
        rep = f"Derived.rep scheme ⟨{name(plan['derived'])}, slot⟩"
        table = f"Constant.Route := ⟨{name(method)}, {fail}, {nat(plan['offsets'][method])}⟩"
    elif plan["router"] == "sized":
        module, theorem = "Sized", "sized"
        order = plan["order"]
        count = sum(m["op"] == "move" for m in plan["methods"])
        if count >= len(order):
            raise ValueError("No terminal read")
        moves = seq(methods[k] for k in order[:count])
        reads = seq(methods[k] for k in order[count:-1])
        table = (f"Split := ⟨{moves}, {reads}, {methods[order[-1]]}, target, {fail}, "
                 f"{16 + 10*count}, {nat(plan['offsets'][order[-1]] - 10)}⟩")
        if "kept" in plan:
            module, theorem = "Project", "Complement.compact"
            rep = f"Complement.rep scheme {name(plan['kept'])}"
        elif "derived" in plan:
            module, theorem = "Derived", "Derived.compact"
            rep = f"Derived.rep scheme ⟨{name(plan['derived'])}, slot⟩"
    else:
        raise ValueError("Unsupported router")
    return f"""import FormalEVM.Proof.Inventory.{module}
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

namespace InventoryBundle
open FormalEVM EVM DSL.Inventory Proof.Inventory

def sourceBytes : List Nat := {list(raw)}
def scheme : Scheme :=
  ⟨{name(plan["name"])}, {seq(map(name, plan["slots"]))}, {pairs(plan["initial"])},
   {seq(methods.values())}⟩
def runtime : Bytes := {list(runtime)}
def creation : Bytes := {list(creation)}
def slot (x : String) : Nat :=
  (({pairs(plan["layout"].items())} : List (String × Nat)).lookup x).getD 0
def target (m : Entry) : Nat :=
  (({pairs(plan["offsets"].items())} : List (String × Nat)).lookup m.name).getD 0
def table : {table}

theorem decoded : Translation sourceBytes scheme :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem delivered : Certified sourceBytes scheme ({rep}) creation runtime :=
  {theorem} (table := table) decoded (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms delivered
end InventoryBundle
"""


def check_plan(package, parsed):
    data = (package / "plan.json").read_bytes()
    plan = json.loads(data, object_pairs_hook=unique)
    if data != obj(plan) or obj(parsed) != obj({k: plan[k] for k in parsed}):
        raise ValueError("Plan disagrees with submitted source")
    if (package / "abi.json").read_bytes() != obj(parsed["abi"]):
        raise ValueError("ABI disagrees with submitted source")
    names = {m["name"] for m in parsed["methods"]}
    if sorted(plan["order"]) != sorted(names) or set(plan["offsets"]) != names:
        raise ValueError("Incomplete order or offset table")
    if "derived" in plan:
        if ("kept" in plan or plan["router"] not in {"sized", "constant"} or
                plan["derived"] not in parsed["slots"] or
                set(plan["layout"]) != set(parsed["slots"]) - {plan["derived"]}):
            raise ValueError("Invalid derived field or layout")
    elif "kept" in plan:
        if (plan["router"] != "sized" or len(parsed["slots"]) != 2 or
                plan["kept"] not in parsed["slots"] or obj(plan["layout"]) != obj({plan["kept"]: 0})):
            raise ValueError("Invalid complementary storage plan")
    elif set(plan["layout"]) != set(parsed["slots"]):
        raise ValueError("Incomplete storage layout")
    if set(plan) - {"kept", "derived"} != set(parsed) | {"order", "offsets", "layout", "fail", "router"}:
        raise ValueError("Unexpected hints")
    return plan


def setup(folder):
    shutil.copyfile(ROOT / "lean-toolchain", folder / "lean-toolchain")
    (folder / "lakefile.toml").write_text(f"""name = "inventory"
defaultTargets = ["InventoryBundle"]

[[lean_lib]]
name = "InventoryBundle"

[[require]]
name = "formal-evm"
path = {json.dumps(os.path.relpath(ROOT, folder))}
""")


def verify(package, raw, parsed=None, create=False):
    # Never execute the deposited project. Only transport data into the template.
    if not create and (package.is_symlink() or {f.name for f in package.iterdir()}
                       != {*FILES, "manifest.json"} or
                       any(f.is_symlink() or not f.is_file() for f in package.iterdir())):
        raise ValueError("Unexpected package contents")
    if (package / "source.fem").read_bytes() != raw:
        raise ValueError("Source mismatch")
    plan = check_plan(package, parse(raw) if parsed is None else parsed)
    rt = literal(package, "runtime.hex", 24576)
    init = literal(package, "creation.hex", 49152)
    required = certificate(raw, plan, init, rt).encode()
    proof = package / "InventoryBundle.lean"
    if create:
        proof.write_bytes(required)
    elif proof.read_bytes() != required:
        raise ValueError("Proof template differs from required theorem")
    manifest = obj({k: hashlib.sha256((package / k).read_bytes()).hexdigest() for k in FILES})
    if not create and (package / "manifest.json").read_bytes() != manifest:
        raise ValueError("Stale inventory manifest")
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        setup(folder)
        main = folder / proof.name
        main.write_bytes(required)
        print(f"Checking {plan['name']}, {len(init)} creation and {len(rt)} runtime bytes", flush=True)
        run(folder, "build")
        output = run(folder, "env", "lean", "--trust=0", str(main))
        roots = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
        if (len(roots) != 1 or roots[0][0] != "InventoryBundle.delivered" or
                set(roots[0][1].split(", ")) - ALLOWED or "warning:" in output):
            raise ValueError("Unexpected axiom report\n" + output)
        replay = run(folder, "env", "leanchecker", "-v", "InventoryBundle")
        if re.findall(r"^replaying (\S+)$", replay, re.M) != ["InventoryBundle"]:
            raise ValueError("Incomplete Lean replay\n" + replay)
    if create:
        (package / "manifest.json").write_bytes(manifest)
    print(f"Verified {plan['name']} manifest {hashlib.sha256(manifest).hexdigest()}", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("package", type=Path)
    args = cli.parse_args()
    verify(args.package, args.source.read_bytes())


if __name__ == "__main__":
    main()
