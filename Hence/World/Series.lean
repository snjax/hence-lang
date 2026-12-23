import Hence.World.Execution

namespace Hence.World.Execution

variable [H : EVM.Hash]

/-- The transaction dispatcher supplies the initial access lists. A new
    transaction snapshots persistent storage and clears transaction-local
    observations, refunds and transient storage. -/
structure Opening where
  warm : Address → Bool := fun _ => false
  warmSlot : Address → Nat → Bool := fun _ _ => false
  /-- Supplied once per transaction. Sibling and nested calls read this value. -/
  timestamp : Fin EVM.modulus := 0

def Opening.enter (o : Opening) (j : State) : State :=
  {ledger := {j.ledger with state :=
    {timestamp := o.timestamp,original := j.ledger.state.current,current := j.ledger.state.current}},
   warm := o.warm,warmSlot := o.warmSlot}

structure Invocation where
  frame : Frame
  /-- None continues the existing transaction at the same call depth. -/
  opening : Option Opening := none

def Invocation.enter (i : Invocation) (j : State) : State :=
  match i.opening with
  | none => j
  | some o => o.enter j

/-- Every call starts from its predecessor's actual post-state. A failed
    call still has a receipt. Unsupported execution stops the whole series. -/
def series : List Invocation → State → Option (List Outcome × State)
  | [], j => some ([],j)
  | i :: rest, j => do
    let a ← run (i.enter j) i.frame
    let (receipts,final) ← series rest a.pending
    return (a :: receipts,final)

inductive Explains {α : Type} (linked : State → α → Prop)
    (step : State → α → Frame → Outcome → α → Prop) :
    List Invocation → State → α → List Outcome → State → α → Prop
  | nil {j z} (base : linked j z) : Explains linked step [] j z [] j z
  | cons {i : Invocation} {rest j z a t receipts final last}
      (pre : linked j z) (entry : linked (i.enter j) z)
      (exec : run (i.enter j) i.frame = some a) (proof : step (i.enter j) z i.frame a t)
      (tail : Explains linked step rest a.pending t receipts final last) :
      Explains linked step (i :: rest) j z (a :: receipts) final last

theorem explainSeries {α : Type} {linked : State → α → Prop}
    {step : State → α → Frame → Outcome → α → Prop} {allowed : Frame → Prop}
    (preserves : ∀ {j z}, linked j z → ∀ o : Opening, linked (o.enter j) z)
    (one : ∀ {j z f}, linked j z → allowed f →
      ∃ a t, run j f = some a ∧ step j z f a t ∧ linked a.pending t)
    {j : State} {z : α} {calls : List Invocation} (h : linked j z)
    (ok : ∀ i ∈ calls, allowed i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains linked step calls j z receipts final last ∧ linked final last := by
  induction calls generalizing j z with
  | nil => exact ⟨[],j,z,rfl,.nil h,h⟩
  | cons i rest ih =>
    have enter : linked (i.enter j) z := by
      unfold Invocation.enter
      split
      · exact h
      · exact preserves h _
    obtain ⟨a,t,exec,proof,next⟩ := one enter (ok i (by simp))
    obtain ⟨receipts,final,last,runTail,steps,post⟩ := ih next (fun b hb => ok b (by simp [hb]))
    refine ⟨_,_,_,?_,.cons h enter exec proof steps,post⟩
    simp [series,exec,runTail]

end Hence.World.Execution
