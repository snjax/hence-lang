"""Compile a checked expression, or independently verify a supplied package.

Only the checked parser consumes source text. The verifier rebuilds Lean
from raw bytes, natural numbers and a closed set of IR instructions.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import prove
import verify

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.checked import Block, compile_ast, compile_loop
from backend.generate import Image

WORK = ROOT / ".work"
FILES = ("creation.hex", "runtime.hex", "abi.json", "meter.json", "Certificate.lean", "plan.json")
FEES = ("creationIntrinsic", "creationFrame", "deployment", "selector", "successFrame")


def fees(solver):
    return FEES[:-1] + ("limit",) if solver else FEES


def build():
    WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Solver", "FormalEVM.DSL.Json"],
                   cwd=ROOT, check=True)


def describe(source, *, solver=False):
    with TemporaryDirectory(dir=WORK) as folder:
        f = Path(folder) / "source.fem"
        f.write_bytes(source)
        return json.loads(subprocess.check_output(
            ["lean", "--run", "scripts/CheckedSource.lean", f] + (["solver"] if solver else []), cwd=ROOT,
            env=verify.environment(folder)))


def runtime(tag, block, *, labels=None):
    def short(n):
        return n.to_bytes(2, "big")
    head = (bytes.fromhex("5f3560e01c63") + tag.to_bytes(4, "big")
            + bytes.fromhex("18341761") + short(4+32*block.arity)
            + bytes.fromhex("36101715602257")  # good = 34
            + bytes.fromhex("5b5f5ffd")        # reject = 23
            + bytes.fromhex("5b5f5260205ff3")  # reply = 27
            + bytes.fromhex("5b601b"))
    head += b"".join(b"\x61"+short(4+32*j)+b"\x35" for j in reversed(range(block.arity)))
    im = Image()
    im.emit("STOP " * 23 + "reject: " + "STOP " * (len(head)-23))
    block.emit(im)
    rt = head + im.link()[len(head):]
    if labels is not None:
        labels.update(im.labels)
    if len(rt) > 24576:
        raise ValueError("runtime exceeds the code size limit")
    return rt


def initcode(rt):
    n = len(rt)
    w = 1 if n <= 255 else 2
    return (bytes([0x34, 0x60, 12+w, 0x57, 0x5f+w]) + n.to_bytes(w, "big")
            + bytes([0x80, 0x60, 16+w, 0x5f, 0x39, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd]) + rt)


def loader(n):
    if n <= 255:
        return prove.boot_proof(n)
    copy = prove.boot_fee(n)-28
    return f"""theorem creation (i : Input) (gas : Nat) :
    run init i gas = (boot rt {prove.boot_fee(n)} i).settle gas := by
  apply verified (n := 10)
  {prove.advance(1, ['i.value'], 2)}
  {prove.advance(3, ['14','i.value'], 3)}
  have edge : step init i ⟨3,[14,i.value],[]⟩ =
      if i.value = 0 then .next 10 ⟨4,[],[]⟩ else .next 10 ⟨14,[],[]⟩ := by rfl
  unfold boot
  split
  next h =>
    rw [ite_eq_left h] at edge
    rw [advance edge (by simp)]
    {prove.advance(7, [str(n)], 3)}
    {prove.advance(8, [str(n)] * 2, 3)}
    {prove.advance(10, ['18',str(n),str(n)], 3)}
    {prove.advance(11, ['0','18',str(n),str(n)], 2)}
    {prove.advance(12, [str(n)], copy, 'rt')}
    {prove.advance(13, ['0',str(n)], 2, 'rt')}
    rw [halt (g := 0) (r := false) (data := rt) (by rfl)]
  next h =>
    rw [ite_eq_right h] at edge
    rw [advance edge (by simp)]
    {prove.rejection(14, [])}"""


def dumps(data):
    return json.dumps(data, indent=2, sort_keys=True) + "\n"


def loads(text):
    return json.loads(text, object_pairs_hook=verify.unique)


def hint(text):
    rows = loads(text)
    if not isinstance(rows, list):
        raise ValueError("expected an array of steps")
    steps = []
    for row in rows:
        match row:
            case ["calc", str(name), bool()] if name in ("add", "sub", "mul", "div"):
                pass
            case ["pop"] | ["quotient"] | ["test", "eq" | "lt"]:
                pass
            case ["const" | "swap" | "dup", int(n)] if type(n) is int and 0 <= n < 1 << 256:
                pass
            case _:
                raise ValueError("invalid stack instruction")
        steps.append(tuple(row))
    # Arity is always sourced from the checked input, never a plan field.
    return Block(0, tuple(steps)).plan_lean()


SETTINGS = """set_option maxHeartbeats 16000000
set_option maxRecDepth 64000"""


def prepared_hint(text):
    fields = loads(text)
    if not isinstance(fields, dict) or set(fields) != {"layout", "setup", "update"}:
        raise ValueError("expected setup, layout, and update")
    layout = fields["layout"]
    if not isinstance(layout, list) or not all(type(i) is int and 0 <= i < 64 for i in layout):
        raise ValueError("expected a layout of parameter indices")
    return "⟨" + ", ".join([str(layout), hint(dumps(fields["setup"])), hint(dumps(fields["update"]))]) + "⟩"


def pipeline_hint(text):
    fields = loads(text)
    if not isinstance(fields, dict) or set(fields) != {"links", "result"} or not isinstance(fields["links"], list):
        raise ValueError("expected pipeline links and result")
    links = []
    for pair in fields["links"]:
        if (not isinstance(pair, dict) or set(pair) != {"dest","plan"}
                or type(pair["dest"]) is not int or not 0 <= pair["dest"] <= 24575):
            raise ValueError("invalid continuation")
        links.append(f"⟨{pair['dest']}, {prepared_hint(dumps(pair['plan']))}⟩")
    return "⟨[" + ", ".join(links) + "], " + hint(dumps(fields["result"])) + "⟩"


def update_hint(text):
    fields = loads(text)
    if not isinstance(fields, dict) or set(fields) != {"keys", "pipe"}:
        raise ValueError("expected slot keys and a pipeline")
    keys = fields["keys"]
    if not isinstance(keys, list) or not all(type(i) is int and 0 <= i < 65536 for i in keys):
        raise ValueError("invalid slot keys")
    return f"⟨{keys}, {pipeline_hint(dumps(fields['pipe']))}⟩"


def documents(source, package, *, solver=False, prepared=False, pipeline=False, update=False):
    module = "Solver" if solver else "Contract"
    profile = "Checked.Solver" if solver else "Checked"
    parser, plan_type = profile, "List IR.Checked.Step"
    if prepared:
        solver = True
        module, profile = "Prepared.Contract", "Checked.Prepared"
        parser, plan_type = "Source.Prepared", "IR.Checked.Prepared.Plan"
    if pipeline:
        module, profile = "Pipeline.Contract", "Checked.Pipeline"
        parser, plan_type = "Source.Pipeline", "IR.Checked.Pipeline.Plan"
    if update:
        module, profile = "Update.Contract", "Checked.Update"
        parser, plan_type = "Source.CheckedUpdate", "IR.Checked.Update.Plan"
    names = FEES[:-1] + ("stages",) if pipeline or update else fees(solver)
    init, rt = [bytes.fromhex(package[f"{p}.hex"]) for p in ("creation", "runtime")]
    meter = loads(package["meter.json"])
    if (not isinstance(meter, dict) or set(meter) != set(names)
            or not all(type(n) is int and n >= 0 for n in meter.values())):
        raise ValueError("expected checked selector and prices")
    numbers = " ".join(str(meter[k]) for k in names)
    encode = update_hint if update else pipeline_hint if pipeline else prepared_hint if prepared else hint
    plan = encode(package["plan.json"])
    cert = f"""import FormalEVM.IR.Checked.{module}

namespace FormalEVM.Certificate
open EVM Proof
{SETTINGS}

def source : List Nat := {list(source)}
def rt : Bytes := {list(rt)}
def init : Bytes := {list(init)}
def plan : {plan_type} := {plan}

{loader(len(rt))}

theorem certified : IR.{profile}.Certified source init rt {numbers} plan :=
  IR.{profile}.certify creation (by decide +kernel) (by decide +kernel)

end FormalEVM.Certificate
"""
    json_module = "FormalEVM.DSL.Fixed.Json" if update else "FormalEVM.DSL.Json"
    export = "Lean.toJson [s.signature.json]" if update else "DSL.abiJson s.abi"
    expected = f"""import FormalEVM.IR.Checked.{module}
import {json_module}
namespace FormalEVM.Request
{SETTINGS}
def raw : List Nat := {list(source)}
def Delivery : Prop := IR.{profile}.Certified raw {list(init)} {list(rt)} {numbers} {plan}
#eval match DSL.{parser}.parse raw with
  | .error e => throw (IO.userError e)
  | .ok s => IO.println ("ABI " ++ ({export}).compress)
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


def propose(source, details, *, optimize=True, budget=12000):
    solver = "limit" in details
    if solver:
        block = compile_loop(details["arity"], details["ast"], details["limit"],
                             epsilon=details.get("epsilon", 1), optimize=optimize, budget=budget)
    else:
        block = compile_ast(details["arity"], details["ast"], optimize=optimize, budget=budget)
    tag = details["selector"]
    rt = runtime(tag, block)
    init = initcode(rt)
    base, boot, total = prove.prices(rt, init)
    last = details["limit"] if solver else 49 + 4 + 6*block.arity + block.score()[0] + 14
    meter = dict(zip(fees(solver), (base, boot, total, tag, last)))
    return {"creation.hex": init.hex()+"\n", "runtime.hex": rt.hex()+"\n",
            "meter.json": dumps(meter), "plan.json": dumps(block.steps)}


def check(source, package, *, solver=False, prepared=False, pipeline=False, update=False):
    cert, expected, binding = documents(source, package, solver=solver, prepared=prepared, pipeline=pipeline, update=update)
    if package.get("Certificate.lean", cert) != cert:
        raise ValueError("certificate differs from the reconstructed statement or proof")
    package = dict(package, **{"Certificate.lean": cert})
    with TemporaryDirectory(dir=WORK) as tmp:
        package["abi.json"] = verify.replay(package, Path(tmp), expected, binding)
    return package


def controls(source, package, *, solver=False):
    """Check byte-level substitutions in the kernel, independent of text comparison."""
    rt = bytes.fromhex(package["runtime.hex"])
    meter = loads(package["meter.json"])
    plan = hint(package["plan.json"])
    tag, frame = meter["selector"], meter[fees(solver)[-1]]
    tests = []
    offsets = [0, 6, 25, 33, len(rt)-1]
    if solver:
        arity = (int.from_bytes(rt[14:16], "big")-4)//32
        # Limit, countdown SUB, loop JUMPI. Use the actual standalone layout.
        offsets += [37+4*arity+2, len(rt)-arity-12, len(rt)-arity-4]
    for pc in offsets:
        bad = bytearray(rt)
        bad[pc] ^= 1
        tests.append((source, bad, tag, frame, plan))
    tests += [(source+b"!", rt, tag, frame, plan), (source, rt, tag+1, frame, plan),
              (source, rt, tag, frame+1, plan), (source, rt, tag, frame, "[.pop]")]
    module = "Solver" if solver else "Contract"
    profile = "Checked.Solver" if solver else "Checked"
    lines = [f"import FormalEVM.IR.Checked.{module}", SETTINGS, f"open FormalEVM.IR.{profile}"]
    for raw, code, t, f, p in tests:
        lines.append(f"example : validates {list(raw)} {list(code)} {t} {f} {p} = false := by decide +kernel")
    with TemporaryDirectory(dir=WORK) as tmp:
        f = Path(tmp) / "Controls.lean"
        f.write_text("\n".join(lines) + "\n")
        subprocess.run(["lean", "--trust=0", f], cwd=ROOT, env=verify.environment(tmp), check=True)
    print(f"Rejected {len(tests)} substituted claims in the kernel.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--verify", type=Path)
    parser.add_argument("--solver", action="store_true", help="compile or verify a capped iterate(...) body")
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--budget", type=int, default=12000)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    source = args.source.read_bytes()
    build()
    if args.verify:
        package = {k:(args.verify/k).read_bytes().decode("utf-8") for k in FILES}
    else:
        package = propose(source, describe(source, solver=args.solver),
                          optimize=not args.baseline, budget=args.budget)
    package = check(source, package, solver=args.solver)
    if args.controls:
        controls(source, package, solver=args.solver)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        for title, data in package.items():
            (args.out/title).write_text(data)
    print("Kernel replay completed.", package["meter.json"].strip())


if __name__ == "__main__":
    main()
