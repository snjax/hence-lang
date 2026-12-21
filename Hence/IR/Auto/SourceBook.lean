import Hence.DSL.Fixed.Source
import Hence.DSL.Guards
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Reduce
import Lean.Meta.Transform

/- Specialize the closed denotation for Fixed inference. Delivery checks
definitional equality against Row.endpoint, independently of this code. -/
open Hence DSL.Fixed

namespace HenceSourceBook
open Lean Meta

deriving instance Lean.ToExpr for Atom
deriving instance Lean.ToExpr for Field
deriving instance Lean.ToExpr for Event
deriving instance Lean.ToExpr for Operand
deriving instance Lean.ToExpr for Emission
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for ErrorDecl
deriving instance Lean.ToExpr for Guard
deriving instance Lean.ToExpr for Row
deriving instance Lean.ToExpr for Model

private def specialize (r : Row) : MetaM Expr := do
  let kept := [``LE.le, ``requireOr, ``ite, ``query, ``action, ``ackAction, ``Bind.bind, ``Pure.pure, ``liftM,
    ``transferUnits, ``finiteDebit, ``DSL.Checked.sub, ``Context.sender, ``State.supply,
    ``State.balances, ``State.limits]
  withCanUnfoldPred (fun cfg info =>
      if kept.contains info.name then pure false else canUnfoldDefault cfg info) do
    reduce (mkApp (mkConst ``Row.endpoint) (toExpr r))

private def proposal (id : Ident) : Elab.Term.TermElabM Model := do
  let raw ← Elab.Term.elabTerm id none
  let some nums ← getListLitOf? (← zetaReduce (← whnf raw)) getNatValue? | throwError "expected literal bytes"
  match parse nums.toList with
  | .error why => throwError "{why}"
  | .ok model => return model

elab "book_model% " raw:ident : term => do
  return toExpr (← proposal raw)

elab "book_methods% " raw:ident : term => do
  let m ← proposal raw
  mkListLit (mkApp (mkConst ``Endpoint) (mkConst ``State)) (← m.rows.mapM (fun r => liftM (specialize r)))

end HenceSourceBook

namespace HenceSourceBook

/- Derive the complete entry policy once from the structurally checked ABI.
The proof works on all word lists, including invalid arity and dirty words. -/

private def accepts (ts : List DSL.Ty) (xs : List Nat) :=
  ts.length == xs.length && (ts.zip xs).all fun (t,n) => t.fits n

private theorem matchesWire (ks : List Field) (ts : List DSL.Ty) (xs : List Nat)
    (wire : ks.mapM wireAtom = some ts) : DSL.Fixed.accepts (ks.flatMap Field.layout) xs = accepts ts xs := by
  induction ks generalizing ts xs with
  | nil => simp at wire; subst ts; cases xs <;> rfl
  | cons k ks ih =>
    cases ts <;> simp [List.mapM_cons,Option.bind_eq_some_iff] at wire
    obtain ⟨a,b⟩ := wire
    cases k with
    | vector => cases a
    | scalar t =>
      cases t <;> simp [wireAtom] at a <;> subst_vars <;>
        cases xs <;> simp [Field.layout,DSL.Fixed.accepts,ih _ _ b,accepts,Atom.accepts,DSL.Ty.fits,Bool.and_left_comm]

private theorem entry {σ : Type} (m : DSL.Method) (d : Endpoint σ) (inputs : d.header.inputs.mapM wireAtom = some m.inputs)
    (mode : m.mutability = if d.header.view then .view else .nonpayable) : Admission m d := by
  intro c s msg
  have gate : d.header.accepts c.args = m.toSignature.accepts c.args := matchesWire _ _ _ inputs
  have static : (m.mutability == .nonpayable) = !d.header.view := by rw [mode]; cases d.header.view <;> rfl
  refine ⟨gate,static,?_⟩
  cases ok : m.toSignature.accepts c.args <;> cases st : c.static <;> cases h : d.header.view <;>
    simp [execute,Endpoint.run,gate,static,h,ok,st,Flow.replay,DSL.Method.execute]

private theorem entryAll {σ : Type} (ds : List (Endpoint σ)) (ms : List DSL.Method)
    (same : ds.mapM (signatureOf ∘ Endpoint.header) = some (ms.map DSL.Method.toSignature)) :
    Admissions ms ds := by
  induction ds generalizing ms with
  | nil => cases ms <;> simp [Admissions] at *
  | cons d ds ih =>
    cases ms <;> simp [List.mapM_cons,Option.bind_eq_some_iff] at same
    obtain ⟨h,t⟩ := same
    refine ⟨entry _ _ ?_ ?_, ih _ t⟩
    all_goals
      simp [signatureOf,Option.bind_eq_some_iff] at h
      grind

section
open DSL

private theorem readStep (c : DSL.Context) (inputs : List DSL.Ty) (r : Rule)
    (len : inputs.length = c.args.length) (t : knownRead inputs r = true) :
    Frame.step c {} r = some {} := by
  unfold knownRead at t
  split at t
  · rfl
  · simp [len] at t
    simp [Frame.step,enabled,Frame.apply,Expr.eval,t]
  · contradiction

private theorem stops (c : DSL.Context) (inputs : List DSL.Ty) (rs : List Rule)
    (len : inputs.length = c.args.length) (ro : c.static = true)
    (h : firstEffect (rs.dropWhile (knownRead inputs)) = true) :
    rs.foldlM (Frame.step c) {} = some (({} : Frame).fail .staticViolation) := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    cases t : knownRead inputs r
    · simp only [List.dropWhile_cons,t,Bool.false_eq_true,↓reduceIte] at h
      change unconditional r = true at h
      unfold unconditional at h
      split at h <;> try contradiction
      all_goals
        simp [List.foldlM_cons,Frame.step,enabled,Frame.apply,ro]
        exact Frame.stopped_fold rfl
    · simp [t] at h
      simp [List.foldlM_cons,readStep c inputs r len t,ih h]

private theorem matchesStatic (ms : List Method) {m : Method} (mem : m ∈ ms)
    (safe : m.name ∉ staticExceptions ms) (c : DSL.Context) : execute m c = m.execute c := by
  unfold execute
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have head : firstEffect (m.body.dropWhile (knownRead m.inputs)) = true := by
      apply Classical.byContradiction
      intro bad
      apply safe
      exact List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨mem,by simp [bad,h.2]⟩,rfl⟩
    have len : m.inputs.length = c.args.length :=
      eq_of_beq (Bool.and_eq_true_iff.mp h.1.2).1
    simp [Method.execute,h.1.2,stops c m.inputs m.body len h.1.1 head,Frame.close,Frame.fail]
  · rfl

private theorem agrees (ms : List Method) {excluded : List String} (h : staticExceptions ms = excluded) :
    EntryAgreement ms excluded := by
  subst excluded
  refine ⟨rfl, fun m mem c h => ?_⟩
  rcases h with rw|bad|safe
  · simp [execute,rw]
  · simp [execute,bad]
  · exact matchesStatic ms mem safe c

end

theorem bindSource {raw : List Nat} {model : Model} {ds : List (Endpoint State)} {events : List Event}
    {errors : List ErrorDecl}
    (checked : (parse raw).toOption = some model ∧
      (DSL.Source.Factory.parse raw).toOption.map (fun f => (f.entry.inputs, f.program.contract.abi)) =
        interfaceOf ds events errors ∧
      (DSL.Source.Factory.parse raw).toOption.map (fun f => staticExceptions f.program.contract.methods) =
        some model.staticExceptions)
    (methods : ds = model.rows.map Row.endpoint) (logs : events = model.events)
    (faults : errors = model.errors) : Bound raw model ds events errors := by
  refine ⟨checked,methods,logs,faults,?_⟩
  intro f decoded
  refine ⟨?_,agrees _ (by simpa [decoded] using checked.2.2)⟩
  apply entryAll
  have shape := checked.2.1.symm
  rw [decoded, Option.map_some] at shape
  simp [interfaceOf,Option.bind_eq_some_iff] at shape
  obtain ⟨_,ks,_,_,_,_,_,_,_,h⟩ := shape
  exact ks.trans (congrArg some (congrArg DSL.Interface.functions h))

end HenceSourceBook
