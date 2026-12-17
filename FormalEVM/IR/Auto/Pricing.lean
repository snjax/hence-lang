import FormalEVM.IR.Auto.GroupReady

/-! A charge and threshold chosen before the budget. The threshold includes
the stipend guard of SSTORE. Replaying a local call with a larger budget can
change only the exceptional branch and the amount of gas left. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof
set_option maxHeartbeats 1000000

variable {σ : Type} {encode : σ → List Nat} {a : σ} {j t : State} {f : World.Frame}
    {o : Outcome} {d : Endpoint σ} {events : List Event}
    {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} {acts : Bool}
    {r : DSL.Fixed.Result σ} {exit : World.Exit}

def Charge (j : State) (f : World.Frame) (t : State) (exit : World.Exit)
    (cost need : Nat) : Prop :=
  cost ≤ need ∧ ∀ gas, run j {f with gas} =
    some (if gas < need then ⟨j,.exception,0,[]⟩ else ⟨t,exit,gas-cost,[]⟩)

def Billed (j : State) (f : World.Frame) (t : State) (exit : World.Exit) : Prop :=
  ∃ cost need, Charge j f t exit cost need

theorem Charge.unique {cost need cost' need' : Nat}
    (h : Charge j f t exit cost need) (h' : Charge j f t exit cost' need')
    (normal : exit ≠ .exception) : cost = cost' ∧ need = need' := by
  have same := fun gas => Option.some.inj ((h.2 gas).symm.trans (h'.2 gas))
  have equal : need = need' := by
    rcases Nat.lt_trichotomy need need' with low | eq | high
    · have e := congrArg (fun o : Outcome => o.exit) (same need)
      simp only [low,↓reduceIte,Nat.lt_irrefl] at e
      exact False.elim (normal e)
    · exact eq
    · have e := congrArg (fun o : Outcome => o.exit) (same need')
      simp only [high,↓reduceIte,Nat.lt_irrefl] at e
      exact False.elim (normal e.symm)
  have used := congrArg (fun o : Outcome => o.gasLeft) (same need)
  simp only [equal,Nat.lt_irrefl,↓reduceIte] at used
  exact ⟨by have := h.1; have := h'.1; omega,equal⟩

theorem Charge.current {cost need : Nat} (h : Charge j f t exit cost need)
    (actual : run j f = some o) :
    (f.gas < need ∧ o = ⟨j,.exception,0,[]⟩) ∨
    (need ≤ f.gas ∧ o = ⟨t,exit,f.gas-cost,[]⟩) := by
  have eq := Option.some.inj (actual.symm.trans (h.2 f.gas))
  split at eq
  · exact .inl ⟨by assumption,eq⟩
  · exact .inr ⟨by omega,eq⟩

/-- Local semantics. A rejected ABI width on a narrow method is a source
failure even on a static frame, since the width check precedes TSTORE. -/
inductive Metered (j : State) (f : World.Frame) (acts : Bool) :
    DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop where
  | returned (r : DSL.Fixed.Result σ) (t : State)
      (bill : Billed j f t (.returned (payload r.values))) : Metered j f acts (.done r)
  | rejected (bill : Billed j f j (.reverted [])) : Metered j f acts .fail
  | explained (msg : DSL.Fixed.Reason) (bill : Billed j f j (.reverted msg.encode)) :
      Metered j f acts (.reason msg)
  | staticViolation {prog : DSL.Fixed.Flow (DSL.Fixed.Result σ)} (write : acts = true) (ro : f.readOnly = true)
      (failure : run j f = some ⟨j,.exception,0,[]⟩) : Metered j f acts prog

namespace Metered

theorem progress (h : Metered j f acts (.done r))
    (allowed : acts = false ∨ f.readOnly = false) :
    ∃ t cost need, Charge j f t (.returned (payload r.values)) cost need := by
  cases h with
  | returned _ t bill => exact ⟨t,bill⟩
  | staticViolation write ro _ => simp [write,ro] at allowed

private theorem classify {need cost : Nat} {rev : Bool} {data : Bytes} {u : Storage.State}
    (price : cost ≤ need)
    (eq : ∀ gas, run j {f with gas} =
      some (if gas < need then ⟨j,.exception,0,[]⟩
            else ⟨patch j f.owner u,if rev then .reverted data else .returned data,gas-cost,[]⟩))
    (bad : rev = true → prog = .fail ∧ u = project j f.owner ∧ data = [])
    (good : rev = false → ∃ r, prog = .done r ∧ data = payload r.values) :
    Metered j f acts prog := by
  cases rev with
  | true =>
    obtain ⟨rfl,rfl,rfl⟩ := bad rfl
    rw [patch_project] at eq
    exact .rejected ⟨cost,need,price,eq⟩
  | false =>
    obtain ⟨r,rfl,rfl⟩ := good rfl
    exact .returned r _ ⟨cost,need,price,eq⟩

theorem getter
    (cert : ∃ cap rev data u, Surface.Agrees d a (Surface.message j f) (World.Pure.input f)
      (project j f.owner) rev data u ∧ Gate.Tariff j f cap rev data u) :
    Metered j f false (Remote.program d a j f) := by
  obtain ⟨_,rev,data,u,agree,cost,need,price,_,eq⟩ := cert
  apply classify price eq
  · intro r
    rcases agree with ⟨_,ret,same,path⟩ | ⟨_,_,h,_⟩
    · exact ⟨path,same,ret⟩
    · simp [r] at h
  intro r
  rcases agree with h | ⟨x,_,_,ret,_,path⟩
  · exact absurd h.1 (by simp [r])
  exact ⟨{state := a,values := [x]},path,by simpa [payload] using ret⟩

theorem query {slots : Query.Reads σ}
    (cert : Query.Receipt j f (Query.Agrees slots d a (Surface.message j f)
      (World.Pure.input f) (project j f.owner))) :
    Metered j f false (Remote.program d a j f) := by
  obtain ⟨cost,rev,data,u,agree,eq⟩ := cert
  apply classify (rev := rev) (data := data) (u := u) (Nat.le_refl cost) eq
  · rintro rfl
    exact ⟨agree.2.2,agree.2.1,agree.1⟩
  rintro rfl
  obtain ⟨x,_,ret,_,path⟩ := agree
  exact ⟨{state := a,values := [x]},path,by simpa [payload] using ret⟩

theorem emittedAs {ack : Bool}
    (cert : if f.readOnly then run j f = some ⟨j,.exception,0,[]⟩
      else Receipt j f (Eventful.WithAck ack events encode d a (Surface.message j f)
        (World.Pure.input f) (project j f.owner)) ack) :
    Metered j f true (Remote.program d a j f) := by
  split at cert
  · exact .staticViolation rfl (by assumption) cert
  obtain ⟨cost,need,rev,u,price,agree,eq⟩ := cert
  apply classify (rev := rev) (u := u)
    (data := if rev then [] else successBytes ack) price (by cases rev <;> exact eq)
  · rintro rfl
    exact ⟨agree.2,agree.1,rfl⟩
  rintro rfl
  obtain ⟨b,logs,path,_⟩ := agree
  exact ⟨{state := b,values := if ack then [1] else [],logs},path,by cases ack <;> rfl⟩

theorem emitted
    (cert : if f.readOnly then run j f = some ⟨j,.exception,0,[]⟩
      else Receipt j f (Eventful.Agrees events encode d a (Surface.message j f)
        (World.Pure.input f) (project j f.owner))) :
    Metered j f true (Remote.program d a j f) :=
  emittedAs (ack := false) (events := events) (encode := encode) cert

theorem write
    (cert : if f.readOnly then run j f = some ⟨j,.exception,0,[]⟩
      else Receipt j f (Agrees encode d a (Surface.message j f)
        (World.Pure.input f) (project j f.owner))) :
    Metered j f true (Remote.program d a j f) := by
  apply emitted (events := []) (encode := encode)
  cases ro : f.readOnly <;> simp only [ro,Bool.false_eq_true,↓reduceIte] at cert ⊢
  rotate_left
  · exact cert
  obtain ⟨cost,need,rev,u,price,agree,eq⟩ := cert
  exact ⟨cost,need,rev,u,price,Eventful.silent agree,eq⟩

end Metered
end FormalEVM.IR.Auto.Coverage
