import FormalEVM.DSL.Semantics
import FormalEVM.DSL.Check

namespace FormalEVM.DSL.Contract

/-- Structural embedding for the admission relation. The larger contract
    may add methods, locations and invariants. Initialization and locked
    entry are intentionally separate obligations. -/
def includes (outer base : Contract) : Bool :=
  base.valid && outer.valid && base.addresses.all outer.addresses.contains &&
    base.invariants.all outer.invariants.contains &&
    base.scalars.all outer.scalars.contains && base.fields.all outer.fields.contains &&
    base.relations.all outer.relations.contains &&
    base.events.all outer.events.contains && base.errors.all outer.errors.contains &&
    base.methods.all (fun m => outer.method m.name == some m)

variable {outer base : Contract} {name : String} {ctx : Context}
  {replies : List Reply} {out : Outcome} {next : State}

private theorem facts (h : outer.includes base = true) :
    base.valid = true ∧ outer.valid = true ∧
    (∀ s, outer.invariant s → base.invariant s) ∧
    (∀ m ∈ base.methods, outer.method m.name = some m) := by
  simp only [includes,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,addrs⟩,is⟩,_⟩,_⟩,_⟩,_⟩,_⟩,methods⟩ := h
  exact ⟨a,b,fun _ inv =>
    ⟨fun f hf => inv.1 f (addrs f hf),fun i hi => inv.2 i (is i hi)⟩,methods⟩

/-- This claim is restricted to known methods. A selector missing from
    the base can legitimately be implemented by the enclosing contract. -/
theorem method_included (h : outer.includes base = true)
    (present : (base.method name).isSome = true) :
    outer.method name = base.method name := by
  obtain ⟨m,look⟩ := Option.isSome_iff_exists.mp present
  have found : m ∈ base.methods := List.mem_of_find?_eq_some look
  unfold method at look
  have foundName := List.find?_some look
  have eq : m.name = name := eq_of_beq foundName
  refine Eq.trans ?_ look.symm
  rw [← eq]
  exact (facts h).2.2.2 m found

/-- Extra invariants can rule out an otherwise unique transition. Failure
    restores the entry state, so it also requires the entry invariant. -/
theorem admits_included (h : outer.includes base = true)
    (present : (base.method name).isSome = true) :
    outer.admits name ctx replies out next ↔
      base.admits name ctx replies out next ∧ outer.invariant ctx.read ∧ outer.invariant next := by
  obtain ⟨a,b,inv,_⟩ := facts h
  obtain ⟨m,look⟩ := Option.isSome_iff_exists.mp present
  simp only [admits,method_included h present,look,a,b,true_and]
  constructor
  · rintro ⟨sender,pre,p,exec,result,post⟩
    have pair : p.realizes base ctx.read next ∧ outer.invariant next := by
      unfold Plan.realizes at *
      cases pr : p.result <;> simp only [pr] at *
      · exact ⟨⟨post.1,inv _ post.2⟩,post.2⟩
      · exact ⟨post,post ▸ pre⟩
    exact ⟨⟨sender,inv _ pre,p,exec,result,pair.1⟩,pre,pair.2⟩
  · rintro ⟨⟨sender,_,p,exec,result,post⟩,pre,final⟩
    refine ⟨sender,pre,p,exec,result,?_⟩
    unfold Plan.realizes at *
    cases pr : p.result <;> simp only [pr] at *
    · exact ⟨post.1,final⟩
    · exact post

/-- Once a base theorem characterizes the sole candidate, the larger
    contract has a solution exactly when the candidate preserves its
    additional invariants. This does not posit an implicit revert. -/
theorem included_solution (h : outer.includes base = true)
    (present : (base.method name).isSome = true) (pre : outer.invariant ctx.read)
    (candidate : Outcome × State)
    (total : ∀ o t, base.admits name ctx replies o t ↔ (o,t) = candidate) :
    (∃ o t, outer.admits name ctx replies o t) ↔ outer.invariant candidate.2 := by
  constructor
  · rintro ⟨o,t,admitted⟩
    obtain ⟨run,_,post⟩ := (admits_included h present).mp admitted
    rw [← (total o t).mp run]
    exact post
  · intro post
    exact ⟨candidate.1,candidate.2,(admits_included h present).mpr
      ⟨(total _ _).mpr rfl,pre,post⟩⟩

theorem included_unique (h : outer.includes base = true)
    (present : (base.method name).isSome = true) (pre : outer.invariant ctx.read)
    (candidate : Outcome × State)
    (total : ∀ o t, base.admits name ctx replies o t ↔ (o,t) = candidate)
    (preserves : outer.invariant candidate.2) :
    outer.admits name ctx replies out next ↔ (out,next) = candidate := by
  rw [admits_included h present,total]
  exact ⟨And.left,fun eq => ⟨eq,pre,by rw [← eq] at preserves; exact preserves⟩⟩

end FormalEVM.DSL.Contract
