"""Check ERC-20 body estimates against the actual Fixed compiler/lifter.

This is a diagnostic replay of the executable cost functions. It does not
replace the client certificate, the predicted DSL success or the deployment
conditions. The initial dispatch and lock acquisition are outside these prices.
"""
import json

import fixed_views
from backend import fixed, fixed_remote, fixed_update_image, lift, lift_remote


EXAMPLES = ("AllowanceCache", "AllowanceQuery", "BatchPay", "Collection", "Deposits",
            "OracleCache", "Product", "Treasury", "CountCache", "Settlement")
# These peers deliberately have no corresponding ERC-20 funding theorem.
UNSUPPORTED = {"CountCache.refresh", "Settlement.record"}


def headers(read, row):
    if read:
        args = fixed_remote.fields(fixed_remote.argument_types(row))
        return [f'⟨{json.dumps(row["method"])}, [{args}], [.scalar .uint], true⟩']
    items = []
    for step in [row, *row.get("following", [])]:
        name, args = step["signature"][:-1].split("(")
        fields = fixed_remote.fields(args.split(",") if args else [])
        items.append(f'⟨{json.dumps(name)}, [{fields}], [.scalar .bool], false⟩')
    return items


def fixture(sample):
    path = fixed.ROOT / "examples" / "fixed" / f"{sample}.lean"
    values = fixed_views.propose(fixed_views.prelude(path), sample)
    plan, getters, updates, methods, _, remotes, sends, calls = values
    reads = [{k: v for k, v in r.items() if k != "method"} for r in remotes]
    out = fixed_update_image.compile_runtime(updates, getters=getters, methods=methods,
                                             order=list(methods), remotes=reads, sends=sends,
                                             creation_plan=plan)
    rows = {r["name"]: r for r in [*remotes, *calls]}
    if not rows or len(rows) != len(out.remote_indices) + len(out.send_indices):
        raise AssertionError(f"{sample} expected one trace per external method")
    yield f"namespace {sample}\ndef runtime : EVM.Bytes := {list(out.code)}"
    for i in (*out.remote_indices, *out.send_indices):
        name = list(methods)[i]
        view = methods[name][2]
        move = i in out.send_indices
        trace = lift_remote.trace(out.code, out.body_pc[i], effects=not view,
                                  mixed=move, arithmetic=move)
        start = out.body_pc[i] + (0 if view else len(lift.ACQUIRE))
        hs = ", ".join(headers(not move, rows[name]))
        kind = "move" if move else "read"
        typ = "Remote.Sequence.Trace" if move else "Remote.Trace"
        # Alter the first opcode and the number of requests independently.
        yield f"""
section
private def trace{i} : {typ} := {trace}
private def methods{i} : List DSL.Fixed.Header := [{hs}]
#eval do
  let tr := trace{i}
  let hs := methods{i}
  let pc := {start}
  let corrupt := runtime.set pc 254
  unless tr.check runtime (EVM.jumpdests runtime) pc do throw (IO.userError "stale lift {sample}.{name}")
  if tr.check corrupt (EVM.jumpdests corrupt) pc then throw (IO.userError "accepted stale trace")
  if (Calls.{kind}Estimate hs.dropLast tr).isSome then throw (IO.userError "accepted missing header")
  let plan := Calls.{kind}Plan hs tr
  let gas := Calls.{kind}Estimate hs tr
  -- Reuse each lifted window on both arms of a synthetic conditional.
  -- Check the numerical pass alone here. TestRemoteLocal checks real jumps.
  let fork : {typ} := .branch 0 tr (.op (.next .label) tr)
  unless Calls.{kind}Estimate hs fork == gas.map (· + 11) do
    throw (IO.userError "incorrect branching price {sample}.{name}")
  let missing : {typ} := .branch 0 tr .done
  if (Calls.{kind}Estimate hs missing).isSome then
    throw (IO.userError "accepted a branch with a missing call")
  IO.println ("FIXED_COST " ++ (Lean.toJson ("{sample}.{name}",plan.isSome,gas)).compress)
end
"""
    yield f"end {sample}"


def main():
    fixed_views.build_modules("IR.Auto.Batch.MovePlan")
    for test in ("TestRemoteLocal.lean", "TestMoveLocal.lean"):
        fixed._lake("env", "lean", "--trust=0", f"scripts/{test}")
    source = """import FormalEVM.IR.Auto.Batch.MovePlan
open FormalEVM IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
-- Checked ADD, SUB, MUL, DIV include PUSH1 and JUMPI. The rejected arm
-- is a boundary of the model, not an additional successful continuation.
example : Calls.readEstimate [] (.calc .div 1 (.calc .sub 1 .reply)) =
    some (30 + 34) := by decide +kernel
example : Calls.moveEstimate [] (.calc .add 1 (.calc .mul 1 .done)) =
    some (28 + 53 + 104) := by decide +kernel
example : Calls.moveEstimate [] (.calc .add 1 .revert) = none := by decide +kernel
"""
    source += "\n".join(line for sample in EXAMPLES for line in fixture(sample))
    out = fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    found = set()
    for line in out.splitlines():
        if not line.startswith("FIXED_COST "):
            continue
        name, (planned, gas) = json.loads(line.removeprefix("FIXED_COST "))
        found.add(name)
        print(name, gas if gas is not None else ("unsupported ABI" if planned else "unpriced trace"))
        if not planned or (gas is None) != (name in UNSUPPORTED):
            raise AssertionError(f"unexpected plan or ABI support for {name}")
    if len(found) != source.count("FIXED_COST ") or not UNSUPPORTED <= found:
        raise AssertionError("incomplete Fixed body estimates")


if __name__ == "__main__":
    main()
