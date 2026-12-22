import Hence.IR.Auto.Batch.MovePlan

/-! Windows recovered by the remote lifter. Each CALL reads the token
    address in slot zero and the client stores the final amount in slot one. -/
namespace TestMoveLocal
open Hence IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed FrameProof
open FrameProof.Remote.Sequence (Trace)

private def ops (xs : List WP.Op) (tail : Trace) :=
  xs.foldr (fun x => Trace.op (.next x)) tail

private def prepare (fromOwner : Bool) (tail : Trace) : Trace :=
  let body := ops [.push 1 32,.zero,.push 1 (if fromOwner then 100 else 68),
    .push 1 28,.zero,.zero,.load] tail
  let third := if fromOwner then ops [.push 1 68,.input,.push 1 96] (.word 3 body) else body
  let second := ops [.push 1 36,.input,.push 1 64] (.word 2 third)
  let first := ops [.push 1 4,.input,.push 1 32] (.word 1 second)
  ops [.push 4 (if fromOwner then 0x23b872dd else 0xa9059cbb),.zero] (.word 0 first)

private def store (off : Nat) : Trace :=
  ops [.push 1 off,.input,.push 1 1] (.op .store .done)

private def acquired : EVM.Bytes := [96,1,95,93]
private def call (size reject : UInt8) : EVM.Bytes :=
  [96,32,95,96,size,96,28,95,95,84,90,241,95,81,96,1,20,22,61,96,32,20,22,21,96,reject,87]
private def finishBytes (off : UInt8) : EVM.Bytes :=
  [96,off,53,96,1,85,95,95,93,0,91,95,95,253]
private def single := prepare false (.move .direct 60 50 (store 36))
private def singleCode : EVM.Bytes :=
  acquired ++ [99,169,5,156,187,95,82,96,4,53,96,32,82,96,36,53,96,64,82] ++ call 68 60 ++ finishBytes 36
private def send := TokenPeer.interface .transfer
private def spend := TokenPeer.interface .transferFrom

example : single.check singleCode (EVM.jumpdests singleCode) 4 = true := by decide +kernel
example : Calls.moveEstimate [send] single =
    some (2165 + Calls.moveBudget .direct (22109 + 104)) := by decide +kernel

private def debit (bad : UInt8) : EVM.Bytes :=
  [99,35,184,114,221,95,82,96,4,53,96,32,82,96,36,53,96,64,82,96,68,53,96,96,82] ++ call 100 bad
private def pair := prepare true (.move .direct 118 56
  (prepare true (.move .direct 118 108 (store 68))))
private def pairCode := acquired ++ debit 118 ++ debit 118 ++ finishBytes 68
private def mutation := acquired ++ debit 118 ++ debit 117 ++ finishBytes 68

example : pair.check pairCode (EVM.jumpdests pairCode) 4 = true := by decide +kernel
example : Calls.moveEstimate [spend,spend] pair =
    some (2189 + Calls.moveBudget .direct (2189 + Calls.moveBudget .direct (22109 + 104))) :=
  by decide +kernel

-- The second transfer's permission is checked against the new book.
example {σ : Type} {peers keys owner book req target s t}
    {r : DSL.Fixed.Result σ} {k : DSL.Fixed.Reply → DSL.Fixed.Flow (DSL.Fixed.Result σ)}
    (one : Calls.Planned peers keys owner book req target .transferFrom s)
    (_old : Calls.Planned peers keys owner book req target .transferFrom t)
    (two : Calls.Planned peers keys owner (Calls.put book target s) req target .transferFrom t)
    (ok : k (.returned [1]) = .done r) :
    Calls.PredictedMoves peers keys owner r book (.call req (fun _ => .call req k))
      [req.method,req.method] := by
  refine .send one ?_
  fail_if_success refine .send _old ?_
  refine .send two ?_
  rw [ok]
  exact .done

-- A denial after a successful transfer keeps the exact error payload.
-- The proof must still cover that transfer and the updated book.
example {σ : Type} {peers keys owner book req target s} (msg : DSL.Fixed.Reason)
    (step : Calls.Planned peers keys owner book req target .transferFrom s) :
    Calls.PredictedMoves (σ := σ) peers keys owner (.denied msg.encode) book
      (.call req (fun _ => .reason msg)) [req.method] :=
  .send step .reason

example {σ : Type} {peers keys owner book} {msg : DSL.Fixed.Reason} {other : EVM.Bytes}
    (different : other ≠ msg.encode) :
    ¬ Calls.PredictedMoves (σ := σ) peers keys owner (.denied other) book (.reason msg) [] := by
  intro h
  cases h
  exact different rfl

-- A second debit can be impossible only on the book updated by the
-- first. No success claim or reply value is needed for the failed debit.
example {σ : Type} {peers keys owner book req target s}
    (first : Calls.Planned peers keys owner book req target .transferFrom s)
    (disabled : ¬ Calls.Eligible .transferFrom owner req.args s) :
    Calls.PredictedMoves (σ := σ) peers keys owner (.denied []) book
      (.call req (fun _ => .call req (fun _ => .fail))) [req.method,req.method] :=
  .send first (.blocked first.toAddressed (by simpa [Calls.put] using disabled))

example {peers keys owner book req target s}
    (step : Calls.Planned peers keys owner book req target .transferFrom s)
    (disabled : ¬ Calls.Eligible .transferFrom owner req.args (book target)) : False := by
  obtain ⟨events,ok⟩ := step.step
  exact disabled ⟨events,s,ok⟩

-- In direct mode the reject path is costlier than a normal reply.
-- EIP-150 alone retains the difference even on complete child exhaustion.
example : Remote.Sequence.replyGas .direct (.reverted []) = 46 ∧
    World.Execution.AbiCall.Ack.direct.price (.returned (EVM.write 32 1)) = 41 ∧
    2943 - World.Calls.forwarded 2943 2943 = 45 ∧
    2944 - World.Calls.forwarded 2944 2944 = 46 := by decide +kernel

example : pair.check mutation (EVM.jumpdests mutation) 4 = false := by decide +kernel
example : Calls.moveEstimate [spend] pair = none := by decide +kernel
example : Calls.moveEstimate [send,spend] single = none := by decide +kernel
example : Calls.moveEstimate [TokenPeer.interface .approve] single = none := by decide +kernel
example : Calls.moveEstimate [send] (.branch 0 single .revert) =
    some (2175 + Calls.moveBudget .direct (22109 + 104)) := by decide +kernel
example : Calls.moveEstimate [send] (.branch 0 single single) =
    some (2175 + Calls.moveBudget .direct (22109 + 104)) := by decide +kernel
example : Calls.moveEstimate [send] (.branch 0 single (.op (.next .label) single)) =
    some (2176 + Calls.moveBudget .direct (22109 + 104)) := by decide +kernel
example : Calls.moveEstimate [send] (.branch 0 single pair) = none := by decide +kernel
example : Calls.moveEstimate [send] (.branch 0 pair single) = none := by decide +kernel
example : Calls.moveEstimate [] (.log 0 .done) = none := by decide +kernel
example : Calls.moveEstimate [] (.mload .done) = none := by decide +kernel
example : Calls.moveEstimate [] .revert = none := by decide +kernel

-- Different lengths, including an arm without calls, are valid only
-- for the optional schedule. Any absent live price rejects the tree.
example : Calls.moveTreeEstimate (.branch 0 single pair) =
    (Calls.moveEstimate [spend,spend] pair).map (· + 10) := by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 pair single) =
    (Calls.moveEstimate [spend,spend] pair).map (· + 10) := by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 .done single) =
    (Calls.moveEstimate [send] single).map (· + 10) := by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 .revert single) =
    (Calls.moveEstimate [send] single).map (· + 10) := by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 single (.move .direct 0 0 (.mload .done))) = none :=
  by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 (.invoke 0 0 (.mload .done)) single) = none :=
  by decide +kernel
example : Calls.moveTreeEstimate .revert = none := by decide +kernel
example : Calls.moveTreeEstimate .reason = none := by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 .reason single) =
    (Calls.moveEstimate [send] single).map (· + 10) := by decide +kernel
example : Calls.moveTreeEstimate (.branch 0 .reason (.mload .done)) = none := by decide +kernel

#print axioms Hence.IR.Auto.Batch.Timed.Calls.moveEstimateRuns
#print axioms Hence.IR.Auto.Batch.Timed.Calls.optionalMoves
end TestMoveLocal
