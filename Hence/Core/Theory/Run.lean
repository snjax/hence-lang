import Hence.Core.Theory.Relation
import Hence.Core.Spec.Real
import Hence.Core.Theory.Takes
import Hence.Core.Exec.Answer

/-!
Everything that can happen to a contract, as its specification says it. A run is
a list of successful calls by anybody, one after another. A life is the creation
followed by a run. A theorem about a protocol speaks about all runs or all
lives. `Deployed.lean` proves that the deployed bytecode has no others.
-/
namespace Hence.Core.Spec

/-- One successful call, as the contract sees it, without what others did while it was waiting. -/
structure Entered where
  /-- Caller, contract, ether of the call and of the contract, and the block time. -/
  ctx : Ctx
  /-- The method and its arguments, or a plain payment. -/
  input : Input
  /-- The calls to other contracts, with their answers. -/
  acts : List Act := []
  /-- The state afterwards, the results and the events. -/
  result : Outcome

/-- One successful call from outside, with the calls that came in while it was waiting. -/
structure Call extends Entered where
  /-- What others called while this call was waiting for them (`during`), in the order in which these calls ended. A call inside
      one of them stands in the same list, before it. So each entry has the state at the moment when it ended, but it can have
      begun before the entry in front of it, and the list is no run. Views that answer during a static call can be missing in
      it, since they change nothing and pay nobody. -/
  inside : List Entered := []

/-- The methods that can be entered. Outside of a call these are all. -/
abbrev Doors := Option (List String)

/-- An entry, given the open methods. -/
noncomputable def entry (p : Core.Spec) (d : Doors) (s : State) (c : Ctx) (i : Input) : Flow :=
  match d with
  | none => p.enter s c i
  | some ms => p.reenter (some ⟨s,ms⟩) s c i

mutual

/-- What happened to the state while a call was waiting for the answer to `q`: any successful calls of the open methods, listed as in
    `Call.inside`. The contract itself is the caller only of what it asks for, so of the call `q`, and only if `q` goes to itself.
    This allows more than the chain does: nothing says that `q` was made only once, or that the answer is the result of this call. -/
inductive Meanwhile (p : Core.Spec) (me now : Nat) : Request → Doors → State → List Entered → State → Prop
  | none (q : Request) (d : Doors) (s : State) : Meanwhile p me now q d s [] s
  | call {q : Request} {d : Doors} {s t : State} {acts : List Act} {r : Outcome} {xs ys : List Entered} (c : Ctx) (i : Input) (real : c.Real)
      (self : c.self = me) (time : c.time = now) (mine : c.sender = me → q.to = some me ∧ q.seen p = i) (goes : Succeeds p me now (entry p d s c i) acts xs r)
      (rest : Meanwhile p me now q d r.state ys t) : Meanwhile p me now q d s (xs ++ ⟨c,i,acts,r⟩ :: ys) t

/-- `Flow.Goes`, where the state after a call to others is one that they can have left behind, by the calls in the second list. -/
inductive Succeeds (p : Core.Spec) (me now : Nat) : Flow → List Act → List Entered → Outcome → Prop
  | done (r : Outcome) : Succeeds p me now (.done r) [] [] r
  | shut {q : Request} {k : State → Reply → Flow} {acts : List Act} {xs : List Entered} {r : Outcome} (s : State) (a : Reply)
      (rest : Succeeds p me now (k s a) acts xs r) : Succeeds p me now (.call q none k) (⟨q,a,none,s⟩ :: acts) xs r
  | window {q : Request} {w : Window} {k : State → Reply → Flow} {acts : List Act} {xs ys : List Entered} {r : Outcome} {s : State}
      (a : Reply) (during : Meanwhile p me now q (some w.methods) w.state xs s) (rest : Succeeds p me now (k s a) acts ys r) :
      Succeeds p me now (.call q (some w) k) (⟨q,a,some w.state,s⟩ :: acts) (xs ++ ys) r

end

/-- The specification permits this call in the state `s`. -/
structure Call.Fits (p : Core.Spec) (me : Nat) (s : State) (c : Call) : Prop where
  real : c.ctx.Real
  self : c.ctx.self = me
  /-- Nobody else calls with the address of this contract, see `Open.Steps.Apart`. -/
  stranger : c.ctx.sender ≠ me
  goes : Succeeds p me c.ctx.time (p.enter s c.ctx c.input) c.acts c.inside c.result

/-- The calls lead from the first state to the last one. `me` is the address of the contract. -/
inductive Run (p : Core.Spec) (me : Nat) : State → List Call → State → Prop
  | nil (s : State) : Run p me s [] s
  | cons {s t : State} {c : Call} {cs : List Call} (fits : c.Fits p me s) (rest : Run p me c.result.state cs t) :
      Run p me s (c :: cs) t

/-- The constructor with these arguments creates the contract. It cannot call others. -/
structure Born (p : Core.Spec) (me : Nat) (c : Ctx) (args : List Nat) (r : Outcome) : Prop where
  real : c.Real
  self : c.self = me
  typed : accepts p.creation.inputs args = true
  goes : (p.create c args).Goes [] r

/-- The time never goes back: no call is in an earlier block than the creation or a call before it. -/
def Forward (born : Nat) (cs : List Call) : Prop := (born :: cs.map (·.ctx.time)).Pairwise (· ≤ ·)

/-- A contract from its creation to some moment. -/
@[takes_for_granted "block times never decrease, and no transaction is sent from the address of the contract itself (an account that delegates to its code by EIP-7702 is not the contract, and nothing is said about it)"]
structure Life (p : Core.Spec) where
  me : Nat
  /-- Who created it, when, and with how much ether. -/
  creator : Ctx
  args : List Nat
  first : Outcome
  born : Born p me creator args first
  calls : List Call
  state : State
  run : Run p me first.state calls state
  /-- Every chain has such block times, but the bytecode does not enforce it. So it is an assumption about the chain. -/
  ordered : Forward creator.time calls

variable {p : Core.Spec} {me now : Nat}

theorem Succeeds.goes {f : Flow} {acts : List Act} {xs : List Entered} {r : Outcome} (h : Succeeds p me now f acts xs r) : f.Goes acts r := by
  induction h using Succeeds.rec (motive_1 := fun _ _ _ _ _ _ => True) with
  | none | call => trivial
  | done r => exact rfl
  | shut s a _ ih => exact ⟨⟨rfl,rfl⟩,ih⟩
  | window a _ _ _ ih => exact ⟨⟨rfl,rfl⟩,ih⟩

theorem Run.append {s t u : State} {cs ds : List Call} (a : Run p me s cs t) (b : Run p me t ds u) : Run p me s (cs ++ ds) u := by
  induction a with
  | nil => exact b
  | cons fits _ ih => exact .cons fits (ih b)

theorem Run.one {s : State} {c : Call} (fits : c.Fits p me s) : Run p me s [c] c.result.state := .cons fits (.nil _)

/-- Each call of a run is permitted in the state where it happened. -/
theorem Run.fits {s t : State} {cs : List Call} (h : Run p me s cs t) : ∀ c ∈ cs, ∃ u, c.Fits p me u := by
  induction h with
  | nil => nofun
  | cons fits _ ih => exact fun d m => (List.mem_cons.mp m).elim (fun e => ⟨_,e ▸ fits⟩) (ih d)

/-- What each call keeps, every run keeps. -/
theorem Run.keeps {I : State → Prop} (each : ∀ (s : State) (c : Call), c.Fits p me s → I s → I c.result.state) {s t : State} {cs : List Call}
    (h : Run p me s cs t) (start : I s) : I t := by
  induction h with
  | nil => exact start
  | cons fits _ ih => exact ih (each _ _ fits start)

/-- What the constructor establishes and each call keeps holds at every moment. -/
theorem Life.keeps {I : State → Prop} (h : Life p) (starts : ∀ c args r, Born p h.me c args r → I r.state)
    (each : ∀ (s : State) (c : Call), c.Fits p h.me s → I s → I c.result.state) : I h.state :=
  Run.keeps each h.run (starts _ _ _ h.born)

end Hence.Core.Spec
