import Hence.Market.ShareProgress

/-! Compare an economic prediction with a verified metered forecast. Include
    every entered call, even those inside a reverting child. A parent can
    turn an exceptional child halt into an empty revert, so the parent's
    exit alone cannot certify an economic refusal. -/
namespace Hence.Market.Replay.Next.OrderForecast
open World World.Execution IR.Auto.ServiceReplay
attribute [local irreducible] run project
set_option maxRecDepth 30000

/-- Project away only the gas fields. Actual budgets and gas left remain
    in the journal returned by the forecast. -/
structure Child where
  kind : Kind
  frame : Frame
  exit : Exit
  deriving DecidableEq, Repr

def Child.read (src dst : Address) (data : Bytes) (exit : Exit) : Child :=
  ⟨.staticCall,⟨dst,dst,src,0,data,0,true⟩,exit⟩

def Child.call (src dst : Address) (value : Nat) (data : Bytes) (exit : Exit) : Child :=
  ⟨.call value,⟨dst,dst,src,value,data,0,false⟩,exit⟩

def child (a : Observation) : Child := ⟨a.kind,{a.frame with gas := 0},a.exit⟩

structure Prediction (α : Type) where
  calls : List Child
  fill : Option α := none
  deriving Repr

variable {α : Type} {k : State} {i : Request} {o : Outcome}

def Trace (p : Prediction α) (o : Outcome) : Prop :=
  o.observed.map child = p.calls ∧
  (∀ a ∈ o.observed, a.exit ≠ .exception ∧ a.exit ≠ .refused) ∧
  (o.exit.success = true ∨ o.exit = .reverted [])

instance (p : Prediction α) (o : Outcome) : Decidable (Trace p o) := by
  unfold Trace
  infer_instance

/-- Keep the full frames and error payloads above, and reuse the settlement
    check and rollback rule shared with liquidity orders. -/
def Prediction.expected (p : Prediction α) : Expectation α :=
  ⟨p.fill,p.calls.map fun c => Reply.read ⟨c.kind,c.frame,c.exit,0⟩⟩

def Matches (k : State) (i : Request) (p : Prediction α) (post : α → Outcome → Prop)
    (o : Outcome) : Prop :=
  Trace p o ∧ match p.fill with
    | none => RolledBack k i o
    | some a => post a o

def check (i : Request) (p : Prediction α) (post : α → Outcome → Prop)
    [∀ a o, Decidable (post a o)] (r : Option (Option Outcome)) : Bool :=
  i.keep && r.join.any (fun o => decide (Trace p o)) && p.expected.accepts post r

/-- The reversible journal is the frame entry on every failed execution,
    even after successful child writes. -/
private theorem restored {j : State} {p : Process} {a : Outcome} {policy : Inspection}
    (path : Watched policy j p a) (fail : a.exit.success = false) : a.pending = j := by
  induction path with
  | next _ _ ih => exact ih fail
  | halt _ => simp only [close] at fail ⊢; simp [fail]
  | enter _ _ _ _ _ _ ih => exact ih fail

/-- A metered forecast already gives the exact journal. Derive the
    terminal condition without replaying the parent to establish coverage. -/
private theorem terminal (ran : driveJournal k [i] = some ([i.record k o],i.settle k o))
    (exit : o.exit.success = true ∨ o.exit = .reverted []) : Exact.Terminal (i.credit k) o := by
  rcases exit with ok | revert
  · left
    cases x : o.exit <;> simp [x, Exit.success] at ok ⊢
  have frame : run (i.credit k) i.frame = some o := by
    cases eq : run (i.credit k) i.frame with
    | none => simp [driveJournal,eq] at ran
    | some a =>
      by_cases pay : i.payable k
      · simp [driveJournal,pay,eq,Request.record] at ran
        exact congrArg some ran.1
      · simp [driveJournal,pay] at ran
  have path := (watchRun (protect := fun _ _ _ => True) (by intros; trivial) rfl frame).2.1
  exact .inr ⟨restored path (by rw [revert]; rfl),.inl revert⟩

theorem checked {p : Prediction α} {post : α → Outcome → Prop} [∀ a o, Decidable (post a o)]
    {r : Option (Option Outcome)}
    (forecast : ∀ o, r = some (some o) →
      driveJournal k [i] = some ([i.record k o],i.settle k o))
    (pass : check i p post r = true) :
    ∃ o, r = some (some o) ∧ driveJournal k [i] = some ([i.record k o],i.settle k o) ∧
      Matches k i p post o := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨keep,o,answer,children⟩,ok⟩ := pass
  have result : r = some (some o) := by
    cases r with
    | none => contradiction
    | some v => exact congrArg some answer
  have ran := forecast o result
  obtain ⟨a,ran',post⟩ := p.expected.confirmed post keep
    ⟨o,result,ran,terminal ran children.2.2⟩ ok
  have same : o = a := Option.some.inj (congrArg
    (fun t => t.bind fun r => r.1.head?.map (·.receipt)) (ran.symm.trans ran'))
  subst a
  exact ⟨o,result,ran,children,post.2⟩

end Hence.Market.Replay.Next.OrderForecast
