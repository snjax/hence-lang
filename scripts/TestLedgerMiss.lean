import FormalEVM.IR.Auto.Batch.LedgerMiss
import FormalEVM.CurveLP.Catalog
import FormalEVM.LP.Catalog

namespace FormalEVM.TestLedgerMiss
open World World.Execution IR.Auto IR.Auto.Batch Leaf
open ServiceReplay JournalReplay
set_option maxRecDepth 16000

-- Two unrelated dispatch implementations, using their existing storage certificates.
private def outside (f : Frame) := ∀ m, ¬ CurveLP.Accepts m (Pure.input f)
private theorem refused : Ledger.Rejects CurveLP.code outside :=
  fun _ bad e st => ⟨_,CurveLP.unknown _ bad e st⟩
example : Ledger.Rejects LP.code (fun f => ∀ m, ¬ Token.Accepts m (Pure.input f)) :=
  fun _ bad e st => ⟨_,LP.unknown _ bad e st⟩

private def hs := Ledger.headers CurveLP.External.withKeys
private theorem checked : Ledger.validHeaders hs = true := by native_decide
private def target : Address := 100

example {d : Ledger.Domain} {j k : State} {s : DSL.State} {qs : List RecordedCall} {xs : List Request}
    (initial : ((CurveLP.External.withKeys d).peer target ()).ready j s)
    (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (keys : d.keys = Ledger.collect target (visits qs))
    (hits : ∀ f ∈ visits qs, f.owner = target → (∃ h ∈ hs, matchesHeader h f = true) ∨ outside f) :
    Linked (Ledger.peerWithMiss (CurveLP.External.withKeys d) target () refused) s qs k :=
  Ledger.linkWithMiss (d := d) (c := CurveLP.External.withKeys d) (token := target)
    (live := ()) refused initial played direct checked rfl rfl keys hits

-- Any execution, even without a representation invariant or a gas floor.
example {j : State} {f : Frame} {o : Outcome} (bad : outside f)
    (native : Calls.precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = CurveLP.code)
    (ran : Executed j f o) : o.observed = [] ∧ o.pending = j ∧ o.exit.success = false :=
  (refused.result bad native installed ran).rollback

-- Missing a key cannot classify a well-formed request as a wire rejection.
example {c : Catalog Unit} {miss : Frame → Prop} (proof : Ledger.Rejects c.profile.code miss)
    {f : Frame} (hit : ∃ h ∈ c.entries, matchesHeader h f = true) (missing : c.admits f = false) :
    ¬ (Ledger.peerWithMiss c target () proof).accepts f := by
  rintro (h|h)
  · exact Bool.false_ne_true (missing.symm.trans h)
  · exact h.2 hit

-- Execute the same journal on both byte images. A truncated approve at
-- the exact rejection price and one gas below must produce different exits.
private def run (code : Bytes) (cost : EVM.Input → Nat) : Bool :=
  let j : State := {ledger := {code := fun a => if a = target then code else [], state := {}}}
  let req := fun (data : Bytes) (gas : Nat) => JournalReplay.call 50 target data gas 1 true
  let head := EVM.write 4 (CurveLP.selector .approve)
  let approve := head ++ EVM.write 32 51 ++ EVM.write 32 22
  let read := EVM.write 4 (CurveLP.selector .allowance) ++ EVM.write 32 50 ++ EVM.write 32 51
  let dirty := head ++ EVM.write 32 (2^160 + 51) ++ EVM.write 32 0
  let gas := 100000
  let fee := cost (Pure.input (req head gas).frame)
  match driveJournal j [req approve gas, req head fee, req head (fee-1),
      req [0xde,0xad,0xbe,0xef] gas, req dirty gas, req read gas] with
  | some (qs@([a,b,c,d,e,f]),_) =>
    a.receipt.exit.success && b.receipt.exit == .reverted [] && b.receipt.gasLeft == 0 &&
    c.receipt.exit == .exception && c.receipt.gasLeft == 0 && d.receipt.exit == .reverted [] &&
    e.receipt.exit == .reverted [] && qs.all (fun q => q.receipt.observed.isEmpty) &&
    f.receipt.exit == .returned (EVM.write 32 22) && Ledger.collect target (visits qs) == [(50,51)]
  | _ => false

example : run CurveLP.code CurveLP.badFee = true := by native_decide
example : run LP.code (fun i => ((LP.dispatch i).map LP.price).getD 40 + 5) = true := by native_decide

end FormalEVM.TestLedgerMiss
