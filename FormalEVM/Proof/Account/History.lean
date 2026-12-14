import FormalEVM.Proof.Account.Frames
import FormalEVM.DSL.Account.Committed

namespace FormalEVM.Proof.Account
open World World.Execution
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

/-- Recover the committed input stream solely from frames and actual
    receipts. In particular, a selected update that rolls back is absent. -/
def accepted (u : String) (f : Frame) (a : Outcome) : List (Nat × Nat) :=
  if a.exit.success = true ∧ EVM.read 4 f.data = EVM.methodID (u ++ "(uint256)") then
    [(f.sender.val,EVM.read 32 (f.data.drop 4))]
  else []

def updates (u : String) : List Invocation → List Outcome → List (Nat × Nat)
  | i :: is, a :: rs => accepted u i.frame a ++ updates u is rs
  | _, _ => []

variable {c : DSL.Contract} {rt : Bytes} {bound : Nat} {slot v u : String} {target : Address}
    {j final : State} {z start t last : DSL.State} {f : Frame} {a : Outcome}
    {e : DSL.Expr} {g : Bool} {prior : List (Nat × Nat)} {calls : List Invocation}
    {receipts : List Outcome}

theorem Reports.committed (h : Reports c bound j z f a t)
    (shape : DSL.Account.Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (prev : DSL.Account.Committed c u start prior z) :
    DSL.Account.Committed c u start (prior ++ accepted u f a) t := by
  rcases h.2.2.2 with ⟨_,_,rfl,halt⟩|⟨m,o,next,dec,step,_,exit⟩
  · have failed : a.exit.success = false := by
      rcases halt with ⟨eq,_⟩|eq <;> rw [eq] <;> rfl
    simpa [accepted,failed] using prev
  · unfold Corresponds at exit
    cases halt : a.exit with
    | refused => rw [halt] at exit; exact False.elim exit
    | exception | reverted =>
      rw [halt] at exit
      rw [exit.2.1]
      simpa [accepted,halt,Exit.success] using prev
    | returned data =>
      rw [halt] at exit
      obtain ⟨rfl,n,ok,_⟩ := exit
      obtain ⟨mem,_,_,sel,_⟩ := dec
      rw [DSL.Contract.abi,shape.methods] at mem
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · have same := DSL.Account.classify shape step (.inl shape.2.1)
        simp only [DSL.Account.getter,DSL.Signature.canonical,String.append_assoc] at sel
        change EVM.read 4 f.data = EVM.methodID (v ++ "(address)") at sel
        simpa [accepted,halt,Exit.success,sel,diff,same] using prev
      · simp only [DSL.Account.setter,DSL.Signature.canonical,String.append_assoc] at sel
        change EVM.read 4 f.data = EVM.methodID (u ++ "(uint256)") at sel
        rw [accepted,ite_eq_left ⟨by rw [halt]; rfl,sel⟩]
        exact prev.write (EVM.read_lt 32 _) step ok

abbrev Timeline (c : DSL.Contract) (bound : Nat) (target : Address)
    (rt : Bytes) (slot : String) :=
  Explains (Linked target rt slot) (Reports c bound)

theorem Timeline.committed (h : Timeline c bound target rt slot calls j z receipts final last)
    (shape : DSL.Account.Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (prev : DSL.Account.Committed c u start prior z) :
    DSL.Account.Committed c u start (prior ++ updates u calls receipts) last := by
  induction h generalizing prior with
  | nil => simpa [updates] using prev
  | cons _ _ _ step _ ih =>
    simp only [updates,← List.append_assoc]
    exact ih (Reports.committed step shape diff prev)

/-- Multiple openings can reset warmth, transient data and refunds.
    None of them changes a persistent word. -/
private theorem enter_current (i : Invocation) (j : State) :
    (i.enter j).ledger.state.current = j.ledger.state.current := by
  unfold Invocation.enter
  split <;> rfl

theorem Timeline.outside (h : Timeline c bound target rt slot calls j z receipts final last)
    (ok : ∀ i ∈ calls, Direct target i.frame)
    (addr : Address) (k : Nat) (away : addr ≠ target ∨ 2^160 ≤ k) :
    final.ledger.state.current addr k = j.ledger.state.current addr k := by
  induction h with
  | nil => rfl
  | @cons i is j z a t receipts final last _ _ _ step _ ih =>
    have isolated : Isolated (i.enter j) i.frame a := step.2.2.1
    have loc := (ok i (by simp)).1
    have other : addr ≠ i.frame.owner ∨ k ≠ i.frame.sender.val := by
      rcases away with ne|large
      · exact .inl (by rw [loc]; exact ne)
      · exact .inr (Nat.ne_of_gt (Nat.lt_of_lt_of_le i.frame.sender.isLt large))
    rw [ih (fun b hb => ok b (List.mem_cons_of_mem i hb)),isolated _ _ other,enter_current]

/-- An audit starts in the exact creation journal or in an arbitrary
    linked state. The successful setters, in order, determine every
    address word independently. Invalid calls and failed setters disappear. -/
structure Audit (c : DSL.Contract) (bound : Nat) (target : Address)
    (rt : Bytes) (slot u : String) (e : DSL.Expr) (calls : List Invocation)
    (j : State) (z : DSL.State) (receipts : List Outcome) (final : State)
    (last : DSL.State) : Prop where
  ran : series calls j = some (receipts,final)
  history : Timeline c bound target rt slot calls j z receipts final last
  linked : Linked target rt slot final last
  committed : DSL.Account.Committed c u z (updates u calls receipts) last
  words : ∀ who : Address,
    (DSL.Account.stream who.val (updates u calls receipts)).foldl (DSL.Cell.accumulate e)
      (some (j.ledger.state.current target who.val)) = some (final.ledger.state.current target who.val)
  outside : ∀ addr k, addr ≠ target ∨ 2^160 ≤ k →
    final.ledger.state.current addr k = j.ledger.state.current addr k

theorem Linked.audit (link : Linked target rt slot j z)
    (abi : Surface.Closed c rt) (model : Refines c slot rt bound)
    (shape : DSL.Account.Shape c slot v u e g)
    (diff : EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)"))
    (ok : ∀ i ∈ calls, Direct target i.frame) :
    ∃ receipts final last, Audit c bound target rt slot u e calls j z receipts final last := by
  obtain ⟨receipts,final,last,ran,history,post⟩ := link.history abi model ok
  have done : DSL.Account.Committed c u z (updates u calls receipts) last := by
    simpa using Timeline.committed history shape diff (start := z) .nil
  refine ⟨_,_,_,ran,history,post,done,?_,Timeline.outside history ok⟩
  intro who
  change (DSL.Account.stream who.val (updates u calls receipts)).foldl (DSL.Cell.accumulate e)
    (some ((project j target).current who.val)) = some ((project final target).current who.val)
  rw [(link.rep _ who.isLt).1,(post.rep _ who.isLt).1]
  exact done.fold shape who.val

end FormalEVM.Proof.Account
