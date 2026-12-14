import TokenLiteral

/-!
Apply the classified theorem to the actual input and owner storage of
EVMLean. A statement about every possible budget uses the same account
map, original storage, access list, logs, caller, static mode and input.
-/
namespace FormalEVM.Bridge.ERC20
open FormalEVM.EVM
open FormalEVM.Token
open FormalEVM.Bridge.Slots
open Ethereum (State UInt256 Sat256)

def fund (s : State) (n : Sat256) : State := {s with machineState.gasAvailable := n}

def Present (s : State) : Prop :=
  ∃ a, s.accountMap.get? s.executionEnv.codeOwner = some a

def storage (s : State) (k : UInt256) : Nat :=
  ((s.accountMap.get! s.executionEnv.codeOwner).storage.getD k ⟨0⟩).toNat

def Reading (s : State) (c : Cell) (z : DSL.State) : Prop :=
  storage s (.ofNat c.slot) = z c.key

def Resident (keys : Scope) (s : State) (z : DSL.State) : Prop :=
  Present s ∧ ∀ c, keys c → Reading s c z

def journal (s : State) := s.substate.logSeries.toList.map Slots.log

def Exceptional (s : State) (fuel : Nat) : Prop :=
  reference s fuel = .error .OutOfGass ∨ reference s fuel = .error .StaticModeViolation

def Reverts (s : State) (cost need : Nat) (payload : Bytes) : Prop :=
  ∀ n : Sat256, ∀ fuel, n.toNat < fuel →
    if n.toNat < need then Exceptional (fund s n) fuel
    else ∃ gasLeft bytes, reference (fund s n) fuel = .ok (.revert gasLeft bytes) ∧
      bytes.data.toList = payload ∧ gasLeft.toNat = n.toNat - cost

def Commits (s : State) (cost need : Nat) (payload : Bytes) (post : State → Prop) : Prop :=
  ∀ n : Sat256, ∀ fuel, n.toNat < fuel →
    if n.toNat < need then Exceptional (fund s n) fuel
    else ∃ t bytes, reference (fund s n) fuel = .ok (.success t bytes) ∧
      bytes.data.toList = payload ∧ gas t = n.toNat - cost ∧ Outside s t ∧ post t

variable {s : State} {img : Bytes} {cost need : Nat} {payload : Bytes}
  {post : Storage.State} {schedule : Nat → Storage.Outcome}

theorem reading (h : Mirror s post) (c : Cell) (z : DSL.State) :
    Reading s c z ↔ c.Matches post z := by
  have a := h.current (.ofNat c.slot)
  rw [UInt256.toNat_ofNat_of_lt c.slot_lt] at a
  unfold Reading Cell.Matches storage
  rw [a]

theorem applyFrame (entry : Pure.Entry img s) (owner : Present s)
    (h : Executes img (Pure.input s) (env s) (project s) schedule)
    (n : Sat256) (fuel : Nat) (bound : n.toNat < fuel) :
    Matches (fund s n) (project s) (schedule n.toNat) (reference (fund s n) fuel) := by
  have ready : Pure.Entry img (fund s n) :=
    ⟨entry.installed,entry.initial,entry.active,entry.length⟩
  exact h (fund s n) ready rfl rfl (projected (s:=fund s n) owner) fuel bound

theorem reverts (entry : Pure.Entry img s) (owner : Present s)
    (h : Executes img (Pure.input s) (env s) (project s)
      (fun g => if g < need then (.exception,project s)
        else (.done true payload (g-cost),project s))) : Reverts s cost need payload := by
  intro n fuel bound
  have m := applyFrame entry owner h n fuel bound
  split at m
  next low => rw [ite_eq_left low]; exact m.2
  next high => rw [ite_eq_right high]; exact m.2

theorem commits (entry : Pure.Entry img s) (owner : Present s)
    (h : Executes img (Pure.input s) (env s) (project s)
      (fun g => if g < need then (.exception,project s)
        else (.done false payload (g-cost),post))) :
    Commits s cost need payload (fun t => Mirror t post) := by
  intro n fuel bound
  have m := applyFrame entry owner h n fuel bound
  split at m
  next low => rw [ite_eq_left low]; exact m.2
  next high =>
    rw [ite_eq_right high]
    obtain ⟨t,bytes,e,b,g,u,h⟩ := m
    exact ⟨t,bytes,e,b,g,⟨u.env,u.other,u.metadata,u.warm,u.rest⟩,h⟩

theorem Commits.map {P Q : State → Prop} (h : Commits s cost need payload P)
    (f : ∀ t, P t → Q t) : Commits s cost need payload Q := by
  intro n fuel bound
  specialize h n fuel bound
  split at h
  next low => rw [ite_eq_left low]; exact h
  next high =>
    rw [ite_eq_right high]
    obtain ⟨t,bytes,e,b,g,u,ht⟩ := h
    exact ⟨t,bytes,e,b,g,u,f t ht⟩

inductive Report (keys : Scope) (s : State) (z : DSL.State) (ty : DSL.Ty) :
    DSL.Outcome → DSL.State → Prop where
  | commit {v : Nat} {trace : List DSL.Effect} {next : DSL.State}
      {data : Bytes} {cost need : Nat}
      (encoded : ReturnData ty v data) (enough : cost ≤ need)
      (exec : Commits s cost need data (fun t => Resident keys t next ∧
        Trace (env s) (project s) trace (journal t) ∧
        ∀ k : UInt256, ¬ Writable (Pure.input s) (env s) k.toNat → storage t k = storage s k)) :
      Report keys s z ty ⟨.success v,trace⟩ next
  | revert {failure : DSL.Failure} {data : Bytes} {cost need : Nat}
      (wire : ErrorData failure data) (enough : cost ≤ need)
      (exec : Reverts s cost need data) :
      Report keys s z ty ⟨.failure failure,[]⟩ z
  | readonly (static : s.executionEnv.perm = false)
      (exec : ∀ n : Sat256, ∀ fuel, n.toNat < fuel → Exceptional (fund s n) fuel) :
      Report keys s z ty ⟨.failure .staticViolation,[]⟩ z

private theorem report {keys : Scope} {ty : DSL.Ty} {z next : DSL.State} {out : DSL.Outcome}
    (entry : Pure.Entry img s) (owner : Present s)
    (r : Receipt img keys ty (Pure.input s) (env s) (project s) z out next) :
    Report keys s z ty out next := by
  cases r with
  | commit encoded logs rep keeps enough exec =>
    refine .commit encoded enough ((commits entry owner exec).map ?_)
    intro t h
    refine ⟨⟨h.existsOwner,fun c k => (reading h c _).mpr (rep c k)⟩,?_,?_⟩
    · rw [journal,←h.logs]
      exact logs
    · intro k outside
      exact (h.current k).symm.trans ((keeps k.toNat outside).trans ((projected owner).current k))
  | revert wire enough exec => exact .revert wire enough (reverts entry owner exec)
  | readonly static exec =>
    refine .readonly (by simpa [env] using static) ?_
    intro n fuel bound
    exact (applyFrame entry owner exec n fuel bound).2

/-- Direct execution on a concrete EVMLean frame. The only layout condition
    on a decoded operation is the same observed-key separation as in the DSL
    certificate. No additional witness for storage or the environment. -/
theorem effective (entry : Pure.Entry Slots.Token.Runtime.rt s)
    (keys : Scope) (z : DSL.State) (valid : DSL.Examples.Token.Reachable z)
    (state : Resident keys s z)
    (layout : ∀ m, Decodes m (Pure.input s) → Covers keys (Pure.input s) (env s) m) :
    let i := Pure.input s
    ((∀ m, ¬ Decodes m i) ∧ ∃ cost, Reverts s cost cost []) ∨
    (∃ m, Decodes m i ∧ (∀ other, Decodes other i → m = other) ∧
      ∃ out next, (∀ a b, Admits m i (env s) z a b ↔ a = out ∧ b = next) ∧
        DSL.Examples.Token.Reachable next ∧ Report keys s z (method m).output out next) := by
  have represented : Represents keys (project s) z := state.2
  rcases classified keys (Pure.input s) (env s) (project s) z valid s.executionEnv.source.isLt
      represented layout with ⟨miss,fee,exec⟩ | ⟨m,dec,unique,out,next,spec,r⟩
  · refine .inl ⟨miss,fee,reverts entry state.1 ?_⟩
    have feeEq (g : Nat) : ((Bill.mk fee true []).settle g,project s) =
        (if g < fee then (.exception,project s) else (.done true [] (g-fee),project s)) := by
      unfold Bill.settle
      split <;> rfl
    simpa only [feeEq] using exec
  · have step := (spec out next).mpr ⟨rfl,rfl⟩
    exact .inr ⟨m,dec,unique,out,next,spec,.call valid step,report entry state.1 r⟩

end FormalEVM.Bridge.ERC20
