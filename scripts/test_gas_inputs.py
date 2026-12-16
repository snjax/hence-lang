"""Check ERC-20 body estimates against the actual Fixed compiler/lifter.

This is a diagnostic replay of the executable cost functions. It does not
replace the client certificate, the predicted DSL success or the deployment
conditions. The initial dispatch and lock acquisition are outside these prices.
"""
import json

import fixed_views
from backend import fixed, fixed_remote, fixed_update_image, lift, lift_remote


EXAMPLES = ("AllowanceCache", "AllowanceQuery", "BatchPay", "Collection", "Deposits",
            "OracleCache", "Product", "Treasury", "CountCache", "Settlement", "ReserveQuotes",
            "VaultPreview")
# These peers deliberately have no corresponding ERC-20 funding theorem.
UNSUPPORTED = {"CountCache.refresh", "Settlement.record", "VaultPreview.remainingAssets"}


def headers(read, row):
    items = []
    if read:
        for step in fixed_remote.steps([row]):
            args = fixed_remote.fields(fixed_remote.argument_types(step))
            items.append(f'⟨{json.dumps(step["method"])}, [{args}], [.scalar .uint], true⟩')
        return items
    for step in [row, *row.get("following", [])]:
        name, args = step["signature"][:-1].split("(")
        fields = fixed_remote.fields(args.split(",") if args else [])
        items.append(f'⟨{json.dumps(name)}, [{fields}], [.scalar .bool], false⟩')
    return items


def fixture(sample):
    path = fixed.ROOT / "examples" / "fixed" / f"{sample}.lean"
    values = fixed_views.propose(fixed_views.prelude(path), sample)
    plan, getters, updates, methods, _, remotes, sends, calls = values
    reads = list(fixed_remote.plans(remotes))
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
                                  mixed=move, arithmetic=move or "result" in rows[name])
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


def fork_window(move, longer_first):
    """Lift two real call sites. Only one continuation pays for an extra label."""
    if move:
        lock = lift.ACQUIRE
        invoke = bytes.fromhex("63a9059cbb5f5260043560205260243560405260205f6044601c5f5f54"
                               "5af15f51600114163d602014161560")
        finish = bytes.fromhex("602435600155") + lift.RELEASE
        method = ".transfer"
        kind, typ = "move", "Remote.Sequence.Trace"
        expected = "2185 + Calls.moveBudget .direct (22109 + 104 + 1)"
    else:
        lock = b""
        invoke = bytes.fromhex("6318160ddd5f52595f6004601c5f545afa3d5914161560")
        finish = bytes.fromhex("595ff3")
        method = ".totalSupply"
        kind, typ = "read", "Remote.Trace"
        expected = "2143 + Calls.queryBudget (TokenPeer.interface .totalSupply) (.direct 0 true) 5"
    size = len(invoke) + 2 + len(finish)
    target = len(lock) + 6 + size + int(longer_first)
    reject = len(lock) + 6 + 2 * size + 2
    entry = lock + bytes([96, 4, 53, 96, target, 87])
    call = invoke + bytes([reject, 87])
    short, long = call + finish, call + b"\x5b" + finish
    first, second = (long, short) if longer_first else (short, long)
    runtime = entry + first + b"\x5b" + second + lift.REJECT
    trace = lift_remote.trace(runtime, 0, effects=move, mixed=move)
    changed = target + 1 + len(invoke)
    return f"""
namespace Fork{kind}{int(longer_first)}
private def image : EVM.Bytes := {list(runtime)}
private def lifted : {typ} := {trace}
private def broken := image.set {changed} 0
example : lifted.check image (EVM.jumpdests image) {len(lock)} = true := by decide +kernel
example : lifted.check broken (EVM.jumpdests broken) {len(lock)} = false := by decide +kernel
example : Calls.{kind}Estimate [TokenPeer.interface {method}] lifted = some ({expected}) :=
  by decide +kernel
end Fork{kind}{int(longer_first)}
"""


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
    source += "".join(fork_window(move, first) for move in (False, True) for first in (False, True))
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
