import FormalEVM.DSL.Service.Semantics

namespace FormalEVM.DSL.Service

def liftPlan (ty : Ty) (p : DSL.Plan) : Plan :=
  ⟨liftOutcome ty p.toOutcome,p.updates⟩

theorem liftPlan_realizes (ty : Ty) (p : DSL.Plan) (c : Contract) (s t : State) :
    (liftPlan ty p).realizes c s t ↔ p.realizes c s t := by
  rcases p with ⟨⟨r,_⟩,_⟩
  cases r <;> rfl

private theorem mapAbi (rs : List Reply) :
    (rs.map Answer.abi).mapM Answer.reply = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.mapM_cons,Answer.reply,ih]

variable {p : Program} {a : Ambient} {c : Context} {name : String} {m : Method}
  {rs : List Reply} {out : Outcome} {t : State}

theorem Program.base_execute (found : p.base.contract.method name = some m) (zero : a.value = 0) :
    p.execute (.named name) a c (rs.map Answer.abi) =
    (m.execute {c with read := a.inject c.read} rs).map (liftPlan m.output) := by
  unfold execute
  simp only [found,zero,bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp only [mapAbi,Option.bind_eq_bind,Option.bind_some]
  cases h : m.execute {c with read := a.inject c.read} rs <;> rfl

/-- An extension neither drops a base behavior nor adds a new one. In
    particular it cannot change any external replies consumed by a view. -/
theorem Program.base_iff (ok : p.valid = true) (base : p.base.contract.valid = true)
    (found : p.base.contract.method name = some m) (zero : a.value = 0) :
    p.admits (.named name) a c (rs.map Answer.abi) out t ↔
    ∃ old, a.admits p.base.contract name c rs old t ∧ out = liftOutcome m.output old := by
  unfold admits Ambient.admits Contract.admits
  rw [base_execute found zero]
  simp only [found,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,ha,pre,post,sender,inv,_,⟨plan,run,rfl⟩,rfl,valid⟩
    exact ⟨plan.toOutcome,⟨ha,pre,post,base,sender,inv,plan,run,rfl,
      (liftPlan_realizes _ _ _ _ _).mp valid⟩,rfl⟩
  · rintro ⟨_,⟨ha,pre,post,_,sender,inv,plan,run,rfl,valid⟩,rfl⟩
    exact ⟨ok,ha,pre,post,sender,inv,_,⟨plan,run,rfl⟩,rfl,
      (liftPlan_realizes _ _ _ _ _).mpr valid⟩

end FormalEVM.DSL.Service
