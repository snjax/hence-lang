"""Specialize one checked source method in a live multi-method image.

The proof covers the runtime table, get_dy, 14 getters, eight local actions,
A, ramp_A, stop_ramp_A and two external-read paths. Other bodies and creation are out of scope.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import checked_update
import verify
from backend import bucket, checked_bucket, generate, lift, lift_kernel, lift_remote, pipeline, regions, three_pool

FILES = ("runtime.hex", "plan.json", "Certificate.lean", "abi.json")


def build():
    checked.WORK.mkdir(exist_ok=True)
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Update.Gated",
                    "FormalEVM.IR.Checked.Update.Json", "FormalEVM.IR.Checked.Gates",
                    "FormalEVM.IR.Checked.Dispatch", "FormalEVM.DSL.Fixed.Json",
                    "FormalEVM.ThreePool.EventBindings", "FormalEVM.ThreePool.ProposalBindings",
                    "FormalEVM.IR.Auto.Projection", "FormalEVM.ThreePool.KernelBindings",
                    "FormalEVM.IR.Auto.OffsetFlow", "FormalEVM.IR.Auto.Calculations",
                    "FormalEVM.IR.Auto.OffsetQuery", "FormalEVM.ThreePool.Math.Ramp",
                    "FormalEVM.IR.Checked.Update.Record", "FormalEVM.ThreePool.RemoteBindings"],
                   cwd=checked.ROOT, check=True)


def pool_layout(details):
    """The untrusted proposer reads the same names that Record.bind checks."""
    query = """import FormalEVM.ThreePool.Storage
import Lean.Data.Json
#eval IO.println (Lean.toJson FormalEVM.ThreePool.slotNames).compress
"""
    with TemporaryDirectory(dir=checked.WORK) as folder:
        names = checked.loads(subprocess.check_output(
            ["lean", "--stdin"], input=query, text=True, cwd=checked.ROOT,
            env=verify.environment(folder)))
    return {field:names.index(field) for field in details["fields"]}


def propose(details, layout, **options):
    rt, plan = checked_bucket.three_pool(details, layout, **options)
    return {"runtime.hex":rt.hex()+"\n", "plan.json":checked.dumps(plan)}


def amplification(rt, bodies):
    """Recover and bind the shared ramp kernel at its final position."""
    pc, live, up, reject = lift_kernel.amplification(rt)
    amp = lift_kernel.Kernel("amplifier", pc, reject, 5, 25, "DSL.ThreePool.Math.ramp",
                             "ThreePool.Math.runRamp", "checkTime")
    calls = {pc: (amp.name, amp.arity)}
    query = lift.trace(rt, bodies["A"], query=True, kernels=calls)
    stop = lift.trace(rt, bodies["stop_ramp_A"], effects=True, kernels=calls)
    change = lift.trace(rt, bodies["ramp_A"], effects=True, kernels=calls, arithmetic=True)
    return f"""open Auto.FrameProof

theorem checkTime : ThreePool.Math.checkRamp code {pc} {live} {up} {reject} = true := by
  verify_regions destinations using ThreePool.Math.checkRamp, ThreePool.Math.Ramp.liveCheck,
    Checked.label, Checked.fork, Checked.finish

{amp.declaration()}

def ampReads : List Query.Trace := [{query}]
def ampStops : List Auto.FrameProof.Flow := [{stop}]
def ampChanges : List Auto.FrameProof.Flow := [{change}]

theorem amplification : ThreePool.ampQuery code route :=
  ThreePool.ampQueryOf ampReads entries destinations (by verify_query_paths)
    (by replay_queries [ThreePool.storage, ThreePool.ampWords, DSL.ThreePool.Pool.amp, amplifier])

theorem reschedule : ThreePool.ampChange code route :=
  ThreePool.ampChangeOf ampChanges entries destinations (by verify_write_paths)
    (by replay_calculations [ThreePool.storage, ThreePool.ampWords, DSL.ThreePool.Pool.amp,
      amplifier, Kernel.eval, DSL.ThreePool.emit])

theorem freeze : ThreePool.ampAction code route :=
  ThreePool.ampActionOf ampStops entries destinations (by verify_write_paths)
    (by replay_events [ThreePool.storage, ThreePool.ampWords, DSL.ThreePool.Pool.amp,
      amplifier, Kernel.eval, modulus, DSL.ThreePool.emit])"""


def hints(rt, methods, pcs):
    """Recover the elected local paths from a final image without assembler labels."""
    bodies = {name:pc + (11 if n else 6)
              for (name, (_, n, _)),pc in zip(methods.items(), pcs, strict=True)}
    views = three_pool.getters().names
    actions = ("revert_new_parameters", "revert_transfer_ownership", "kill_me", "unkill_me")
    events = ("apply_new_fee", "apply_transfer_ownership")
    scheduled = ("commit_new_fee", "commit_transfer_ownership")
    reads = ",\n    ".join(lift.trace(rt, bodies[n]) for n in views)
    writes = ",\n    ".join(lift.trace(rt, bodies[n], effects=True) for n in actions)
    changes = ",\n    ".join(lift.trace(rt, bodies[n], effects=True) for n in events)
    proposals = ",\n    ".join(lift.guarded(rt, bodies[n], arithmetic=True) for n in scheduled)
    surplus = lift_remote.trace(rt, bodies["admin_balances"])
    donation = lift_remote.trace(rt, bodies["donate_admin_fees"], effects=True)
    return f"""def reads : List Auto.WP.Trace := [
    {reads}]

def writes : List Auto.FrameProof.Flow := [
    {writes}]

def changes : List Auto.FrameProof.Flow := [
    {changes}]

def proposals : List Auto.FrameProof.WidthGuard.Trace := [
    {proposals}]

def surplusBody : Auto.FrameProof.Remote.Trace := {surplus}

def donationBody : Auto.FrameProof.Remote.Trace := {donation}

{amplification(rt, bodies)}

open DSL.ThreePool ThreePool in
theorem remotes : ThreePool.remoteSet code route := by
  apply ThreePool.remoteSetOf [(true,surplusBody),(false,donationBody)] entries destinations
  · verify_remote_paths
  replay_remote [surplusBody, donationBody, ThreePool.storage, ThreePool.remoteWords,
    DSL.ThreePool.Math.Triple.Fits, DSL.ThreePool.Math.Triple.get, Pool.surplus,
    Pool.funds, Assets.read, Assets.balanceOf, each, DSL.ThreePool.commit]"""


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
import FormalEVM.ThreePool.EventBindings
import FormalEVM.ThreePool.ProposalBindings
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.IR.Auto.Projection
import FormalEVM.IR.Checked.Update.Record
"""
    data = f"""open EVM IR DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

{regions.image(rt, 0, packed=True)}
def raw : List Nat := {list(source)}
def plan : Checked.Update.Plan := {plan}
def route : Bucket.Plan := {{
  mode := {key}
  methods := [
    {rows}]
  fallback := none }}
"""
    goal = f"""Checked.Update.Gated.Certified raw code DSL.ThreePool.abi.methods
    plan route {target} {ret} ∧
    Checked.Update.Record.Bound ThreePool.slotNames ThreePool.storage raw plan ∧
    Auto.Surface.Projection ThreePool.fields ThreePool.storage ∧
    ThreePool.readSet code route ∧ ThreePool.writeSet code route ∧
    ThreePool.eventSet code route ∧ ThreePool.proposalSet code route ∧
    ThreePool.ampQuery code route ∧ ThreePool.ampAction code route ∧ ThreePool.ampChange code route ∧
    ThreePool.remoteSet code route"""
    cert = imports + """import FormalEVM.IR.Checked.Gates
import FormalEVM.IR.Checked.Dispatch
import FormalEVM.IR.Auto.OffsetFlow
import FormalEVM.IR.Auto.Calculations
import FormalEVM.IR.Auto.OffsetQuery
import FormalEVM.ThreePool.Math.Ramp
namespace FormalEVM.Certificate
""" + data + f"""
theorem destinations : EVM.jumpdests code = {generate.jumpdests(rt)} := by decide +kernel

{bucket.fixed_entry(methods, pcs, "ThreePool")}

{hints(rt, methods, pcs)}

theorem publicReads : ThreePool.readSet code route :=
  ThreePool.publicReadsOf reads entries destinations (by verify_read_paths) (by replay_reads)

theorem localWrites : ThreePool.writeSet code route :=
  ThreePool.localWritesOf writes entries destinations (by verify_write_paths)
    (by replay_writes [ThreePool.storage, DSL.ThreePool.commit])

theorem applyEvents : ThreePool.eventSet code route :=
  ThreePool.applyEventsOf changes entries destinations (by verify_write_paths)
    (by replay_events [ThreePool.storage, ThreePool.queued, DSL.ThreePool.emit])

theorem proposalEvents : ThreePool.proposalSet code route :=
  ThreePool.proposalEventsOf proposals entries destinations (by verify_guard_paths)
    (by replay_updates ThreePool.storage with DSL.ThreePool.Events.all using [DSL.ThreePool.emit, DSL.ThreePool.commit])

theorem sourceAndLayout : (Checked.Update.Gated.validates raw code DSL.ThreePool.abi.methods
    plan route {target} {ret} && Checked.Update.Record.check ThreePool.slotNames raw plan) = true :=
  by decide +kernel

theorem certified : {goal} :=
  ⟨Checked.Update.Gated.certify entries (Bool.and_eq_true_iff.mp sourceAndLayout).1,
   Checked.Update.Record.bind ThreePool.slotCount (Bool.and_eq_true_iff.mp sourceAndLayout).2,
   (by verify_projection ThreePool.fields), publicReads, localWrites, applyEvents, proposalEvents,
   amplification, freeze, reschedule, remotes⟩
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


def controls(folder, package, source):
    """Check negative claims against the same request after independent replay."""
    fields = checked.loads(package["plan.json"])
    methods, _ = three_pool.catalogue()
    tag = methods["get_dy"][0]
    pc, ret = fields["pcs"][list(methods).index("get_dy")], fields["reply"]
    # The first 11 bytes are the nonpayable fixed-size guard. The reply
    # literal follows it. These mutations should fail before the solver.
    invalid = [("code", ret + 1), (f"(code.set {pc} 0)", ret),
               (f"(code.set {pc+11} 0)", ret)]
    # Each inferred check must be enforced with exactly the approved
    # comparison and threshold, including before any timestamp or SLOAD.
    cursor = pc + 11 + len(generate.push(ret)) + 9
    for op, _, n in checked_update.describe(source)["early"]:
        replacement = 0x18 if op == 0 else n - 1
        invalid.append((f"(code.set {cursor+2} {replacement})", ret))
        cursor += 6 if op == 0 else 7
    # A single closed proposition lets kernel reduction share the parse
    # and ABI checks across *all* malformed byte images.
    cases = ", ".join(f"({code}, {r})" for code, r in invalid)
    lines = ["import Expected", "import Certificate", checked.SETTINGS, "namespace FormalEVM.Request", "open IR",
             "example : GatedBucket.check (code.set 1 0) route true = false := by decide +kernel",
             f"example : ([{cases}] : List (EVM.Bytes × Nat)).all (fun pair => "
             "!Checked.Update.Gated.validates raw pair.1 DSL.ThreePool.abi.methods "
             f"plan route ⟨{tag},{pc}⟩ pair.2) = true := by decide +kernel"]
    scalar = next(iter(three_pool.getters().scalars))
    view, action, event = (fields["pcs"][list(methods).index(name)] + 6
                    for name in (scalar, "revert_new_parameters", "apply_new_fee"))
    # Change PUSH1 160 in the address width test to PUSH1 159.
    width = fields["pcs"][list(methods).index("commit_transfer_ownership")] + 11 + 4
    ramp = fields["pcs"][list(methods).index("A")] + 6
    stop = fields["pcs"][list(methods).index("stop_ramp_A")] + 6
    rt = bytes.fromhex(package["runtime.hex"])
    routine, live, up, fail = lift_kernel.amplification(rt)
    # Change the checked product in ramp_A to an addition.
    product = dict(lift.ARITHMETIC)["mul"]
    start = fields["pcs"][list(methods).index("ramp_A")] + 11
    mul = rt.index(product, start) + product.index(0x02)
    # Two sites exercise the shared static read helper and transient lock.
    static = rt.index(bytes.fromhex("5afa1560")) + 1
    lock = fields["pcs"][list(methods).index("donate_admin_fees")] + 6 + 3
    # Keep distinct in-range keys. A wrong binding of names must fail even
    # if the resulting layout would be usable by a standalone solver.
    keys = fields["plan"]["keys"]
    wrong = keys[1:] + keys[:1] if len(keys) > 1 else [1 if keys == [0] else 0]
    lines += [
        "example : Checked.Update.Record.check ThreePool.slotNames raw "
        f"{{plan with keys := {wrong}}} = false := by decide +kernel",
        "end FormalEVM.Request",
        "namespace FormalEVM.Certificate",
        "open IR DSL.ThreePool Auto.FrameProof",
        f"example : Auto.Surface.check (code.set {view} 0) route (EVM.jumpdests code) "
        "ThreePool.fields (pick ThreePool.tags ThreePool.readRows) reads = false := by rw [destinations]; verify_read_paths",
        f"example : Auto.FrameProof.verify (code.set {action} 0) route (EVM.jumpdests code) "
        "(pick methods ThreePool.admin) (pick ThreePool.tags ThreePool.admin) writes = false := by "
        "rw [destinations]; verify_write_paths",
        f"example : Auto.FrameProof.verify (code.set {event} 0) route (EVM.jumpdests code) "
        "(pick methods ThreePool.applying) (pick ThreePool.tags ThreePool.applying) changes = false := by "
        "rw [destinations]; verify_write_paths",
        f"example : Auto.FrameProof.verifyWith WidthGuard.check (code.set {width} 159) route "
        "(EVM.jumpdests code) (pick methods ThreePool.scheduled) (pick ThreePool.tags ThreePool.scheduled) "
        "proposals = false := by rw [destinations]; verify_guard_paths",
        f"example : Auto.FrameProof.verifyWith Query.check (code.set {ramp} 0) route "
        "(EVM.jumpdests code) (pick methods ThreePool.quoteA) (pick ThreePool.tags ThreePool.quoteA) "
        "ampReads = false := by rw [destinations]; verify_query_paths",
        f"example : Auto.FrameProof.verify (code.set {stop} 0) route (EVM.jumpdests code) "
        "(pick methods ThreePool.freezeA) (pick ThreePool.tags ThreePool.freezeA) ampStops = false := by "
        "rw [destinations]; verify_write_paths",
        f"example : Auto.FrameProof.verify (code.set {mul} 1) route (EVM.jumpdests code) "
        "(pick methods ThreePool.changeA) (pick ThreePool.tags ThreePool.changeA) ampChanges = false := by "
        "rw [destinations]; verify_write_paths",
        *[f"example : Auto.FrameProof.verifyWith Remote.validate (code.set {off} 0) route "
          "(EVM.jumpdests code) (pick methods ThreePool.remoteRows) (pick ThreePool.tags ThreePool.remoteRows) "
          "[(true,surplusBody),(false,donationBody)] = false := by rw [destinations]; verify_remote_paths"
          for off in (static, lock)],
        f"example : ThreePool.Math.checkRamp (code.set {routine} 0) {routine} {live} {up} {fail} "
        "= false := by decide +kernel",
        "end FormalEVM.Certificate", ""]
    test = folder / "Controls.lean"
    test.write_text("\n".join(lines))
    subprocess.run(["lean", "--trust=0", test], check=True, cwd=checked.ROOT,
                   env=verify.environment(folder))
    print(f"Kernel rejected {12 + len(invalid)} changes to the gate, quote, layout, reads and actions.")


def check(source, layout, package, *, negative=False):
    cert, expected, binding = documents(source, layout, package)
    if package.get("Certificate.lean", cert) != cert:
        raise ValueError("certificate differs from the reconstructed proof")
    package = dict(package, **{"Certificate.lean":cert})
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        package["abi.json"] = verify.replay(package, Path(tmp), expected, binding)
        if negative:
            controls(Path(tmp), package, source)
    return package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--layout", type=Path, help="optional independent assertion of field keys")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--verify", type=Path)
    parser.add_argument("--objective", choices=("gas", "size"), default="gas")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    source = args.source.read_bytes()
    build()
    details = checked_update.describe(source)
    layout = pool_layout(details)
    if args.layout:
        supplied = checked.loads(args.layout.read_text())
        if not isinstance(supplied, dict) or pipeline.layout_keys(details, supplied) != pipeline.layout_keys(details, layout):
            raise ValueError("layout differs from the named pool storage fields")
    if args.verify:
        package = {k:(args.verify/k).read_bytes().decode("utf-8") for k in FILES}
    else:
        package = propose(details, layout, objective=args.objective)
    package = check(source, layout, package, negative=args.controls)
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        for k,v in package.items():
            (args.out/k).write_text(v)
    print("Kernel replay passed for the table, get_dy, 14 reads, eight actions, A, ramp_A,"
          " stop_ramp_A and two external reads in",
          len(bytes.fromhex(package["runtime.hex"])), "bytes.")


if __name__ == "__main__":
    main()
