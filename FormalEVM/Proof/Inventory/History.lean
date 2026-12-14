import FormalEVM.Proof.Inventory.Meaning

namespace FormalEVM.Proof.Inventory
open EVM IR.Region DSL.Inventory

/-- Calls can share transaction metadata, start a new transaction, or have
    all effects discarded at their frame boundary by their parent. -/
structure Request where
  input : Input
  env : Storage.Env
  gas : Nat
  fresh : Option (Nat → Bool) := none
  commit : Bool := true

def Request.enter (q : Request) (s : Storage.State) : Storage.State :=
  match q.fresh with
  | none => s
  | some w => {current := s.current, warm := w}

def applyCall (c : Bytes) (s : Storage.State) (q : Request) :=
  let entry := q.enter s
  if q.commit then (Storage.run c q.input q.env q.gas entry).2 else entry

def Refreshable (r : Representation) :=
  ∀ q : Request, ∀ s st, r.models s st → r.models (q.enter s) st

theorem refreshDirect (d : Scheme) (slot : String → Nat) : Refreshable (direct d slot) := by
  intro q s st h
  unfold Request.enter
  cases q.fresh <;> exact h

def Witness (d : Scheme) (r : Representation) (c : Bytes)
    (s : Storage.State) (st : DSL.State) (q : Request) (next : DSL.State) :=
  let entry := q.enter s
  let i := q.input
  ((∀ m, ¬Accepts d i m) ∧ next = st ∧
    ∃ fee, ∀ gas, Storage.run c i q.env gas entry = denied entry fee gas) ∨
  ∃ m, Accepts d i m ∧ (∀ j, Accepts d i j → j = m) ∧
    ∃ out t u b, Effect d r c i q.env entry st m out t u b ∧
      next = (if q.commit ∧ b.need ≤ q.gas then t else st)

inductive Audit (d : Scheme) (r : Representation) (c : Bytes) :
    Storage.State → DSL.State → List Request → DSL.State → Prop where
  | nil {s st} : r.models s st → Audit d r c s st [] st
  | cons {s st q qs next last} : r.models s st →
      Witness d r c s st q next →
      (Storage.run c q.input q.env q.gas (q.enter s)).1 ≠ .unsupported →
      Audit d r c (applyCall c s q) next qs last →
      Audit d r c s st (q :: qs) last

variable {d : Scheme} {r : Representation} {c : Bytes}

private theorem one (refines : Refines d r c) (refresh : Refreshable r)
    {s st} (model : r.models s st) (q : Request) (valid : q.env.Valid) :
    ∃ next, Witness d r c s st q next ∧
      (Storage.run c q.input q.env q.gas (q.enter s)).1 ≠ .unsupported ∧
      r.models (applyCall c s q) next := by
  have ready := refresh q _ _ model
  rcases refines q.input q.env _ _ valid ready with ⟨no,fee,run⟩ | ⟨m,yes,uniq,out,t,u,b,h⟩
  · refine ⟨st,.inl ⟨no,rfl,fee,run⟩,?_⟩
    simp only [applyCall,run,denied]
    split <;> split <;> exact ⟨by simp,ready⟩
  · refine ⟨_,.inr ⟨m,yes,uniq,out,t,u,b,h,rfl⟩,?_⟩
    simp only [applyCall,h.exactRun,settle]
    by_cases gas : q.gas < b.need
    · simp only [gas,↓reduceIte,Nat.not_le.mpr gas,and_false,ite_self]
      exact ⟨by simp,ready⟩
    simp only [gas,↓reduceIte,Nat.le_of_not_lt gas,and_true]
    rcases h.kind with ⟨v,res⟩ | ⟨(res|⟨_,res⟩),eq,_⟩
    · rw [res]
      by_cases keep : q.commit = true <;> simp only [keep,↓reduceIte,ne_eq,reduceCtorEq,not_false_eq_true,true_and] <;> first | exact h.valid | exact ready
    · simp [res,eq,ready]
    · simp [res,eq,ready]

theorem history (refines : Refines d r c) (refresh : Refreshable r)
    {s st} (model : r.models s st) (qs : List Request) (valid : ∀ q ∈ qs, q.env.Valid) :
    ∃ last, Audit d r c s st qs last ∧ r.models (qs.foldl (applyCall c) s) last := by
  induction qs generalizing s st with
  | nil => exact ⟨st,.nil model,model⟩
  | cons q qs ih =>
    obtain ⟨next,witness,covered,holds⟩ := one refines refresh model q (valid q (by simp))
    obtain ⟨last,proof,done⟩ := ih holds fun j h => valid j (List.mem_cons_of_mem q h)
    exact ⟨last,.cons model witness covered proof,done⟩

end FormalEVM.Proof.Inventory
