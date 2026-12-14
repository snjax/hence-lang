import FormalEVM.Proof.Account.Launch
import FormalEVM.DSL.Account.Properties

namespace FormalEVM.Proof.Account
open World World.Execution DSL.Account
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

/-- Updates report the sender's new value. Reads report the given
    account, which may differ from the immediate sender. -/
def reportedKey (u : String) (f : Frame) :=
  if EVM.read 4 f.data = EVM.methodID (u ++ "(uint256)") then f.sender.val
  else EVM.read 32 (f.data.drop 4)

/-- A test on every successful return, evaluated against exactly the
    committed prefix at that position. The prefix includes that call. -/
def Outputs (u : String) (test : Nat → List Nat → Nat → Prop)
    (prior : List (Nat × Nat)) : List Invocation → List Outcome → Prop
  | [], [] => True
  | i :: is, a :: rs =>
    let key := reportedKey u i.frame
    let inputs := prior ++ accepted u i.frame a
    (∀ data, a.exit = .returned data → ∃ n, key < 2^160 ∧
      test key (stream key inputs) n ∧ data = EVM.write 32 n) ∧
    Outputs u test inputs is rs
  | _, _ => False

variable {c : DSL.Contract} {rt : Bytes} {bound d : Nat} {slot v u : String} {target : Address}
    {j final : State} {z start t last : DSL.State} {f : Frame} {a : Outcome}
    {e : DSL.Expr} {g : Bool} {prior : List (Nat × Nat)} {calls : List Invocation}
    {receipts : List Outcome}

theorem Reports.returned (h : Reports c bound j z f a t)
    (shape : Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (link : Linked target rt slot j z)
    {data : Bytes} (halt : a.exit = .returned data) :
    reportedKey u f < 2^160 ∧ data = EVM.write 32 (t (.field slot (reportedKey u f))) := by
  rcases h.2.2.2 with ⟨_,_,_,bad⟩|⟨m,o,next,dec,step,_,exit⟩
  · rw [halt] at bad
    simp at bad
  unfold Corresponds at exit
  rw [halt] at exit
  obtain ⟨rfl,n,value,rfl⟩ := exit
  obtain ⟨mem,_,_,sel,fit⟩ := dec
  rw [DSL.Contract.abi,shape.methods] at mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · simp only [getter,DSL.Signature.canonical,String.append_assoc] at sel
    change EVM.read 4 f.data = EVM.methodID (v ++ "(address)") at sel
    change (true && (DSL.Ty.address.fits (EVM.read 32 (f.data.drop 4)) && true)) = true at fit
    simp only [Bool.true_and,Bool.and_true] at fit
    have hw : EVM.read 32 (f.data.drop 4) < 2^160 := of_decide_eq_true fit
    have word := link.rep _ hw
    have small : DSL.Ty.uint.fits (z (.field slot (EVM.read 32 (f.data.drop 4)))) = true :=
      decide_eq_true (word.1 ▸ word.2 : z (.field slot (EVM.read 32 (f.data.drop 4))) < EVM.modulus)
    obtain ⟨rfl,rfl⟩ := (DSL.Account.read shape step.2.1 fit small).mp step
    rw [reportedKey,sel,ite_eq_right diff]
    cases value
    exact ⟨hw,rfl⟩
  · simp only [setter,DSL.Signature.canonical,String.append_assoc] at sel
    change EVM.read 4 f.data = EVM.methodID (u ++ "(uint256)") at sel
    obtain ⟨_,_,_,_,rfl⟩ := shape.effect step value
    rw [reportedKey,ite_eq_left sel]
    exact ⟨f.sender.isLt,by simp [put]⟩

theorem Timeline.initialLink (h : Timeline c bound target rt slot calls j z receipts final last) :
    Linked target rt slot j z := by
  cases h with
  | nil base => exact base
  | cons pre => exact pre

/-- Lift a DSL property proved for arbitrary committed histories to every
    successful getter and setter in actual EVM execution. -/
theorem Timeline.outputs (h : Timeline c bound target rt slot calls j z receipts final last)
    (shape : Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (prev : Committed c u start prior z)
    {test : Nat → List Nat → Nat → Prop}
    (holds : ∀ {ys s}, Committed c u start ys s →
      ∀ who, who < 2^160 → test who (stream who ys) (s (.field slot who))) :
    Outputs u test prior calls receipts := by
  induction h generalizing prior with
  | nil => trivial
  | @cons i is j z a t receipts final last pre entry exec step tail ih =>
    have next := Reports.committed step shape diff prev
    refine ⟨?_,ih next⟩
    intro data halt
    obtain ⟨small,eq⟩ := Reports.returned step shape diff entry halt
    exact ⟨_,small,holds next _ small,eq⟩

theorem Audit.sum (h : Audit c bound target rt slot u (.add (.arg 0) (.arg 1))
    calls j z receipts final last)
    (shape : Shape c slot v u (.add (.arg 0) (.arg 1)) g) (who : Address) :
    final.ledger.state.current target who.val = j.ledger.state.current target who.val +
      (stream who.val (updates u calls receipts)).sum := by
  change (project final target).current who.val = (project j target).current who.val + _
  rw [(h.linked.rep _ who.isLt).1,((Timeline.initialLink h.history).rep _ who.isLt).1]
  exact h.committed.sum shape who.val

/-- Cumulative error of the final physical slot is strictly less than
    one base unit, for arbitrarily many interleaved calls and failures. -/
theorem Audit.error (h : Audit c bound target rt slot u (DSL.Cell.Mean.formula d)
    calls j z receipts final last)
    (shape : Shape c slot v u (DSL.Cell.Mean.formula d) g) (pos : 0 < d) (who : Address) :
    let inputs := stream who.val (updates u calls receipts)
    let exactValue := DSL.Cell.Mean.reference d (j.ledger.state.current target who.val) inputs
    ∃ r, exactValue.num = final.ledger.state.current target who.val * d^inputs.length + r ∧
      r < d^inputs.length := by
  have before : j.ledger.state.current target who.val = z (.field slot who.val) :=
    ((Timeline.initialLink h.history).rep _ who.isLt).1
  have after : final.ledger.state.current target who.val = last (.field slot who.val) :=
    (h.linked.rep _ who.isLt).1
  rw [before,after]
  exact h.committed.error shape pos who.val

theorem Audit.meanOutputs (h : Audit c bound target rt slot u (DSL.Cell.Mean.formula d)
    calls j z receipts final last)
    (shape : Shape c slot v u (DSL.Cell.Mean.formula d) g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (pos : 0 < d) :
    Outputs u (fun key ys n =>
      DSL.Cell.Mean.Tight (DSL.Cell.Mean.reference d (j.ledger.state.current target key) ys) n)
      [] calls receipts := by
  apply Timeline.outputs h.history shape diff (Committed.nil (start := z))
  intro ys s done key small
  have before : j.ledger.state.current target key = z (.field slot key) :=
    ((Timeline.initialLink h.history).rep _ small).1
  rw [before]
  exact done.tight shape pos key

end FormalEVM.Proof.Account
