import FormalEVM.IR.Auto.Version

/-! Optional requirements for an in-place upgrade. Compare the declarations
    bound by Version, so proof generation need not parse either source again. -/
namespace FormalEVM.IR.Auto
open DSL EVM

/-- Each Version certificate includes a source translation. All three
    constructors currently require an empty list of bytes32 overrides. -/
def Version.decoded (param : Bool) (raw : List Nat) : Option Source.Program :=
  if param then (Source.Factory.parse raw).toOption.map (·.program)
  else (Source.parse raw).toOption

theorem Version.program {raw d l init rt param} (v : Version raw d l init rt param) :
    Version.decoded param raw = some ⟨d,[]⟩ := by
  cases v with
  | fixed f => exact f.source.decoded
  | parameter f => simp only [Version.decoded, ite_true, f.source.decoded, Option.map_some]
  | batch f => simp only [Version.decoded, ite_true, f.source.decoded, Option.map_some]

namespace Retention

def published (p : Source.Program) :=
  p.contract.abi.functions.map fun f => (f, p.output f)

structure KeepsABI (a b : Source.Program) : Prop where
  original : a.contract.valid = true
  replacement : b.contract.valid = true
  methods : ∀ h ∈ published a, h ∈ published b
  events : ∀ e ∈ a.contract.events, e ∈ b.contract.events
  errors : ∀ e ∈ a.contract.errors, e ∈ b.contract.errors

def includes {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all fun h => decide (h ∈ ys)

theorem included {α : Type} [DecidableEq α] {xs ys : List α} (h : includes xs ys = true) :
    ∀ x ∈ xs, x ∈ ys :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

def abi (a b : Source.Program) : Bool :=
  a.contract.valid && b.contract.valid && includes (published a) (published b) &&
  includes a.contract.events b.contract.events && includes a.contract.errors b.contract.errors

theorem KeepsABI.checked {a b} (h : abi a b = true) : KeepsABI a b := by
  simp only [abi, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨va,vb⟩,fs⟩,es⟩,errs⟩ := h
  exact ⟨va,vb,included fs,included es,included errs⟩

/-- State is a total read function over logical keys. Compare the two
    specifications on the same reads, including all new fields. The
    previous invariant must hold on every replacement state. -/
structure KeepsBehavior (a b : Contract) : Prop where
  invariant : ∀ s, b.invariant s → a.invariant s
  locked : a.transient = b.transient
  methods : ∀ m ∈ a.methods, m ∈ b.methods
  plans : ∀ m ∈ a.methods, ∀ ctx replies,
    (a.method m.name).bind (·.execute ctx replies) =
    (b.method m.name).bind (·.execute ctx replies)
  steps : ∀ m ∈ a.methods, ∀ lock ctx replies out next, b.invariant ctx.read → b.invariant next →
    (a.enter lock m.name ctx replies out next ↔ b.enter lock m.name ctx replies out next)

def behavior (a b : Contract) : Bool :=
  decide (a.transient = b.transient) && includes a.addresses b.addresses &&
  includes a.invariants b.invariants &&
  a.methods.all fun m => decide (a.method m.name = some m ∧ b.method m.name = some m)

theorem KeepsBehavior.checked {p q : Source.Program} (v : KeepsABI p q)
    (h : behavior p.contract q.contract = true) : KeepsBehavior p.contract q.contract := by
  simp only [behavior, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨lock,addr⟩,inv⟩,lookup⟩ := h
  have lift : ∀ s, q.contract.invariant s → p.contract.invariant s :=
    fun _ hs => ⟨fun x hx => hs.1 x (included addr x hx),fun i hi => hs.2 i (included inv i hi)⟩
  refine ⟨lift,lock,fun m hm => List.mem_of_find?_eq_some (lookup m hm).2,?_,?_⟩
  · intro m hm ctx replies
    rw [(lookup m hm).1,(lookup m hm).2]
  · intro m hm locked ctx replies out next start finish
    have post : ∀ plan : Plan, plan.realizes p.contract ctx.read next ↔
        plan.realizes q.contract ctx.read next := by
      intro plan
      unfold Plan.realizes
      split <;> simp only [finish, lift _ finish]
    simp only [Contract.enter,lock,Contract.admits,v.original,v.replacement,
      (lookup m hm).1,(lookup m hm).2, start, lift _ start, post]

/-- Every previously decoded call to the replacement settles against the
    original DSL on the replacement layout. This includes static calls and
    failed executions. Success may choose any solution of the original
    equations. No equality of gas cost or choice of solution is assumed. -/
theorem KeepsBehavior.runtime {a b l code} (h : KeepsBehavior a b)
    (cert : Runtime b l code) {i e s m} (member : m ∈ a.methods)
    (request : StaticABI.Decodes m i) (env : Storage.Env.Valid e) (start : Good b l s) :
    ∃ r t trace entries, a.admits m.name (context l s e m i) [] ⟨r,trace⟩ (state l t) ∧
      Good b l t ∧ Settles code i e s m r t b.errors entries ∧
      Preserves l s t ∧ Visible b r trace entries := by
  have kept := h.methods m member
  rcases cert i e s env start with bad | ⟨n,_,_,unique,called⟩
  · exact False.elim (bad.1 m kept request)
  obtain rfl := unique m kept request
  obtain ⟨r,t,trace,entries,admitted,good,rest⟩ := called
  refine ⟨r,t,trace,entries,?_,good,rest⟩
  have step := h.steps _ member false (context l s e n i) [] ⟨r,trace⟩ (state l t) start.2 good.2
  simp only [Contract.enter_free] at step
  exact step.mpr admitted

end Retention

/-- The declarations, both code images and the migration share the same
    witnesses. The behavior switch is an input of the requested theorem. -/
def RetainedVersion (behavior first second : Bool)
    (a : List Nat) (createA rtA : Bytes) (b : List Nat) (createB rtB : Bytes) : Prop :=
  ∃ left fromLayout right toLayout,
    Version a left fromLayout createA rtA first ∧
    Version b right toLayout createB rtB second ∧
    Durable fromLayout ∧ Durable toLayout ∧ Compatible left fromLayout right toLayout ∧
    Retention.KeepsABI ⟨left,[]⟩ ⟨right,[]⟩ ∧
    (behavior = true → Retention.KeepsBehavior left right)

theorem RetainedVersion.replacement {behavior first second a ca ra b cb rb}
    (h : RetainedVersion behavior first second a ca ra b cb rb) :
    ReplacementFor first second a ca ra b cb rb := by
  obtain ⟨_,_,_,_,v,w,d,e,c,_⟩ := h
  exact ⟨_,_,_,_,v,w,d,e,c⟩

end FormalEVM.IR.Auto
