import FormalEVM.IR.Auto.Batch.Invariant
import FormalEVM.DSL.Fixed.AssumeBounds
import FormalEVM.DSL.Fixed.Describe
import FormalEVM.DSL.Fixed.Requests
import FormalEVM.DSL.Fixed.Ordered
import FormalEVM.IR.Auto.Batch.JournalReplay
import FormalEVM.IR.Auto.Batch.PairProxyReturns
import FormalEVM.IR.Auto.Remote.Sequence.Linear

/-! Custom errors have checked ABI fields and exact REVERT bytes. The example
    programs below are bytecode fixtures, independent of the ABI encoder. -/
namespace FormalEVM.TestFixedErrors
open DSL.Fixed IR.Auto IR.Auto.Batch
open IR.Auto.Batch.PairProxy

private def insufficient : ErrorDecl :=
  ⟨"ERC20InsufficientBalance", [.scalar .address, .scalar .uint, .scalar .uint]⟩

private def debit : Endpoint Nat :=
  action "debit" [.scalar .uint] fun balance c n =>
    show Flow (Result Nat) from do
      requireOr (n ≤ balance) insufficient [c.sender,balance,n]
      return {state := balance - n}

private def wire (tag sender balance needed : Nat) : EVM.Bytes :=
  EVM.write 4 tag ++ EVM.write 32 sender ++ EVM.write 32 balance ++ EVM.write 32 needed

-- Four full-word stores put the selector at offset 28, followed by three words.
private def reverter (tag sender balance needed : Nat) : EVM.Bytes :=
  ([tag,sender,balance,needed].zipIdx.flatMap fun (word,i) =>
    [0x7f] ++ EVM.write 32 word ++ [0x60, UInt8.ofNat (i*32), 0x52]) ++
  [0x60,100,0x60,28,0xfd]

private def exercise : Except String Unit := do
  let tag := 0xe450d38c
  let expected := wire tag 101 7 11
  let some r := insufficient.reason? [101,7,11] | throw "valid error"
  if insufficient.selector != tag || Coverage.failureBytes (some r) != expected ||
      expected.length != 100 then throw "ERC20InsufficientBalance encoding"
  let text := EVM.write 4 0x08c379a0 ++ EVM.write 32 32 ++ EVM.write 32 2 ++
    [0xc3,0xa9] ++ List.replicate 30 0
  if Coverage.failureBytes (some "é") != text || Coverage.failureBytes none != [] then
    throw "legacy errors"
  for args in [[101,7],[101,7,11,0],[2^160,7,11],[101,2^256,11],[101,7,2^256]] do
    if (insufficient.reason? args).isSome then throw "invalid arity or overflow"
  let flags : ErrorDecl := ⟨"Flags",[.vector .bool 2,.scalar .int128]⟩
  if !(flags.reason? [0,1,2^256-1]).isSome || (flags.reason? [0,2,0]).isSome ||
      (flags.reason? [0,0,2^127]).isSome then throw "vector or signed bounds"
  for ds in [[insufficient,insufficient], [⟨"Panic",[.scalar .uint]⟩],
      [⟨"Bad",[.vector .address 0]⟩], [⟨"",[]⟩], [⟨"1Bad",[]⟩], [⟨"Bad()",[]⟩]] do
    if ErrorDecl.catalogValid ds then throw "invalid error ABI"
  let c : Context := ⟨101,202,1⟩
  let some (.revert (some actual)) := debit.run 7 c [11] false false []
    | throw "typed source rejection"
  if actual != r then throw "wrong source rejection"
  let some (.revert none) := debit.run 7 c [11] true false [] | throw "busy dispatch"
  let some (.revert none) := debit.run 7 c [] false false [] | throw "malformed dispatch"
  let selector := EVM.methodID debit.header.canonical
  let routes := [(selector,debit)]
  let input := EVM.write 4 selector ++ EVM.write 32 11
  let tx : ProjectReplay.Transaction :=
    {deploy := none, sender := 101, target := 202, input, now := 1, limit := 100000,
     used := Access.intrinsic input + 54, result := .reverted expected, logs := [], children := []}
  let .ok 7 := ProjectReplay.stepModel routes 7 tx [insufficient] | throw "model rejection"
  let .error "undeclared DSL error" := ProjectReplay.stepModel routes 7 tx [flags]
    | throw "absent declaration"
  let .error "invalid DSL error ABI" := ProjectReplay.stepModel routes 7 tx [insufficient,insufficient]
    | throw "duplicate ABI"
  for t in [{tx with result := .reverted []}, {tx with result := .reverted (expected.take 99)},
      {tx with result := .reverted (expected ++ [0])}, {tx with result := .returned expected},
      {tx with logs := [⟨202,[],[]⟩]}, {tx with sender := 102},
      {tx with input := EVM.write 4 selector ++ EVM.write 32 7}] do
    if (ProjectReplay.stepModel routes 7 t [insufficient]).toOption.isSome then
      throw "mutated outcome"
  let fixture : ProjectReplay.Model Nat :=
    {ctor := boot [] fun _ => .done 7, methods := [debit], slots := fun n => [n],
     errors := [insufficient]}
  for (sig,sender,bal,n) in [(tag,101,7,11),(tag+1,101,7,11),(tag,102,7,11),(tag,101,11,7)] do
    let code := reverter sig sender bal n
    let j : World.Execution.State :=
      {ledger := {state := {current := fun a k => if a == 202 && k == 0 then 7 else 0},
                  code := fun a => if a == 202 then code else []}}
    let t := {tx with result := .reverted (wire sig sender bal n)}
    -- A matching receipt for mutated bytecode still has to match the source.
    discard <| ProjectReplay.checkTx [] j t
    let accepted := (ProjectReplay.stepModel routes 7 t [insufficient]).toOption.isSome
    if accepted != (t.result == tx.result) then throw "wrong error wire accepted"
    let i := ProjectReplay.setup t
    let entry := i.enter j
    let some receipt := FrameReplay.run entry i.frame | throw "frame execution"
    let q : JournalReplay.Sample := ⟨entry,i.frame,receipt,true,[]⟩
    if (JournalReplay.audit fixture 202 7 [] [q]).toOption.isSome != accepted then
      throw "journal did not enforce typed error"
    if (JournalReplay.audit {fixture with errors := []} 202 7 [] [q]).toOption.isSome then
      throw "journal accepted undeclared error"
  let tr := FrameProof.Remote.Sequence.Trace.reason
  if !tr.check [0xfd] [] 0 || tr.check [0xf3] [] 0 then throw "wrong REVERT opcode"

example : exercise.toOption.isSome = true := by native_decide

example : ReplyBound [debit] 100 := by verify_reply_bound
example : True := by
  fail_if_success have _tooShort : ReplyBound [debit] 99 := by verify_reply_bound
  trivial

-- The proxy-size tactic must reduce the word count even for symbolic amounts.
private def symbolic (n : Nat) (ok : insufficient.accepts [101,7,n] = true) : List (Endpoint Nat) :=
  [action "denied" [] fun _ _ => .reason (.custom insufficient [101,7,n] ok)]

example (n : Nat) (ok : insufficient.accepts [101,7,n] = true) :
    ReplyBound (symbolic n ok) 100 := by verify_reply_bound
example (n : Nat) (_ok : insufficient.accepts [101,7,n] = true) : True := by
  fail_if_success have _tooShort : ReplyBound (symbolic n _ok) 99 := by verify_reply_bound
  trivial

-- Every bound needs the guard. Even the 256-bit slot would overflow at maxUint.
private def tooWide : ErrorDecl := ⟨"TooWide", [.scalar .uint]⟩
private def narrow (n : Nat) := n < 2^160
private def setters : List (Endpoint Nat) :=
  [action "set" [.scalar .uint] fun _ _ n =>
    show Flow (Result Nat) from do
      requireOr (n+1 < 2^160) tooWide [n]
      return {state := n+1}]

private def slots (n : Nat) := [n]
private def fields : List (Surface.FieldRead Nat) := [Surface.scalar "owner" 0 .address id]

private def makeOwner : Constructor Nat := boot [.scalar .uint] fun _ n => show Flow Nat from do
  requireOr (n < 2^160) tooWide [n]
  return n

example : Initially narrow makeOwner := by verify_initial makeOwner with [narrow]
example : Assumed.Starts makeOwner narrow ∧ Assumed.Preserves (fun _ _ => True) narrow setters := by
  verify_assumed_invariant makeOwner, setters with [narrow] finish omega
example (n : Nat) (R : Transcript → Unit → Prop) :
    Dialogue.Describe (requireOr (n < 2^160) tooWide [n]) R ↔ n < 2^160 ∧ R [] () := by
  describe_dialogue [tooWide]

example : Invariant narrow setters := by verify_preservation setters with [narrow]
example : Stable narrow setters := by verify_state_invariant narrow finish omega
example : Stable (FrameProof.Words slots) setters := by verify_slot_bounds slots
example : Stable (Surface.Narrow fields) setters := by verify_field_bounds fields with []
example : Surface.Projection fields slots := by verify_projection fields
example : ReplyBound setters 36 := by verify_reply_bound
example : Dependencies (fun _ _ => False) setters := by verify_requests setters with []
example : ∀ d ∈ setters, Dialogue.Ordered d := by verify_dialogues setters
example : Sends.Ordered setters[0] := by verify_ordered_action
example : Sends.Claim narrow setters "set" (fun _ _ _ _ => []) := by
  verify_fixed_sends with [] finish omega

-- Accepting the largest address as input lets the sum carry into bit 160.
private def weakened : List (Endpoint Nat) :=
  [action "set" [.scalar .uint] fun _ _ n =>
    show Flow (Result Nat) from do
      requireOr (n < 2^160) tooWide [n]
      return {state := n+1}]

example : Stable (FrameProof.Words slots) weakened := by verify_slot_bounds slots
#guard_msgs (drop info) in
#check_failure (show Stable narrow weakened from by verify_state_invariant narrow finish omega)
#guard_msgs (drop info) in
#check_failure (show Stable (Surface.Narrow fields) weakened from by verify_field_bounds fields with [])

-- The request check must keep analysing the continuation after a typed guard.
private def pay : List (Endpoint Nat) :=
  [action "pay" [.scalar .uint] fun _ c n =>
    show Flow (Result Nat) from do
      requireOr (n = 71) tooWide [n]
      transfer n c.sender 1
      return {state := n}]

example : Dependencies (fun _ r => r.target = 71) pay := by verify_requests pay with [transfer,send]
#guard_msgs (drop info) in
#check_failure (show Dependencies (fun _ _ => False) pay from by verify_requests pay with [transfer,send])

-- A symbolic field bound may depend on taking the negative branch.
example (a : World.Address) (n m : Nat) (h : n < 2^256) :
    ¬(2^256 ≤ m) → insufficient.accepts [a.val,n,m] = true := by sequence_error_fit
#guard_msgs (drop info) in
#check_failure (show ∀ (a : World.Address) (n m : Nat), n < 2^256 →
    ¬(2^256 < m) → insufficient.accepts [a.val,n,m] = true from by
  intro a n m h
  sequence_error_fit)

end FormalEVM.TestFixedErrors
