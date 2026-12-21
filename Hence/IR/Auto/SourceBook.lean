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

/- Translation validation for word projections. Check the parsed expression against
   its row independently of lowering and carry the checked equality through
   both interpreters. The proof covers out-of-range results as well. -/
private def projects (spec : DSL.Contract) (m : DSL.Method) (r : Row) :=
  m.output == .uint && m.body.all (knownRead m.inputs) &&
  match m.result, r.op with
  | .scalar n, .total => spec.scalars.contains n && m.inputs.isEmpty
  | .field n (.arg 0), .balance => spec.fields.contains n && m.inputs == [.address]
  | .relation n (.arg 0) (.arg 1), .permission => spec.relations.contains n && m.inputs == [.address,.address]
  | _, _ => false

def checksViews (spec : DSL.Contract) (rs : List Row) : Bool :=
  spec.methods.length == rs.length &&
  (spec.methods.zip rs).all fun (m,r) => m.mutability != .view || projects spec m r

private def value (s : State) (n : Nat) : Flow (Result State) := do
  let v ← (pure n : Flow Nat)
  require (Atom.uint.accepts v = true)
  return {state := s, values := [v]}

private theorem value_agrees (s : State) (m : DSL.Method) (c : DSL.Context) (n : Nat)
    (out : m.output = .uint)
    (hr : m.result.eval {c with responses := []} = some n) :
    ∃ a, viewAnswer s (some (({}:DSL.Frame).close m c)) = some a ∧
      (value s n).replay [] = some a := by
  simp [DSL.Frame.close, DSL.underfunded, DSL.Method.outputValue,out, DSL.Expr.output, hr, DSL.Ty.fits,
        value,Bind.bind,Pure.pure,Flow.bind,require,Atom.accepts]
  by_cases fit : n < 2^256 <;> simp only [Nat.reducePow] at fit <;> simp [fit, Flow.bind, Flow.replay, viewAnswer]

private theorem project (spec : DSL.Contract) (m : DSL.Method) (r : Row)
    (ok : projects spec m r = true)
    (s : State) (msg : Context) (args : List Nat) (ro : Bool)
    (len : m.inputs.length = args.length) :
    let ctx : DSL.Context := {read := readAt spec s, sender := msg.sender, args, static := ro}
    ∃ v, m.result.eval ctx = some v ∧ r.endpoint.body s msg args = value s v := by
  simp only [projects,Bool.and_eq_true] at ok
  obtain ⟨_,h⟩ := ok
  split at h <;> try contradiction
  all_goals
    simp at h
    obtain ⟨mem,inputs⟩ := h
    simp [inputs] at len
    rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at len
    simp [*,DSL.Expr.eval,readAt,Row.endpoint]
    rfl

private theorem reads (c : DSL.Context) (inputs : List DSL.Ty) (rs : List DSL.Rule)
    (len : inputs.length = c.args.length)
    (ok : rs.all (knownRead inputs) = true) :
    rs.foldlM (DSL.Frame.step c) {} = some {} := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨t,h⟩ := Bool.and_eq_true_iff.mp ok
    simp [List.foldlM_cons,readStep c inputs r len t,ih h]

private theorem viewBody (spec : DSL.Contract) (m : DSL.Method) (r : Row)
    (gate : Admission m r.endpoint) (mode : m.mutability = .view)
    (check : projects spec m r = true) : ViewAgreement spec m r.endpoint := by
  intro s msg args ro c
  obtain ⟨_,_,h⟩ := gate c s msg
  cases admitted : m.toSignature.accepts args with
  | false =>
    simp [c,admitted,execute] at h
    exact ⟨_, by rw [show m.execute c = _ from h.1]; rfl, h.2⟩
  | true =>
    have ok : m.toSignature.accepts c.args = true := admitted
    simp [ok,mode,execute] at h
    have run : r.endpoint.run s msg c.args false c.static [] =
               (r.endpoint.body s msg c.args).replay [] := by simpa using h
    have len : m.inputs.length = c.args.length := eq_of_beq (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨n,eval,body⟩ := project spec m r check s msg args ro len
    have prefixOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1)
    obtain ⟨a,src,fixed⟩ := value_agrees s m c n (eq_of_beq prefixOk.1) eval
    refine ⟨a,?_,run.trans ?_⟩
    · simpa [DSL.Method.execute,ok,reads c m.inputs m.body len prefixOk.2] using src
    · change (r.endpoint.body s msg args).replay [] = some a
      rw [body]
      exact fixed

private theorem paired {ms : List DSL.Method} {ds : List (Endpoint State)}
    (admit : Admissions ms ds) : ∀ p ∈ ms.zip ds, Admission p.1 p.2 := by
  induction ms generalizing ds with
  | nil => simp
  | cons m ms ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simpa using And.intro admit.1 (ih admit.2)

private theorem viewAll (spec : DSL.Contract) (rs : List Row)
    (admit : Admissions spec.methods (rs.map Row.endpoint)) (h : checksViews spec rs = true) :
    Views spec (rs.map Row.endpoint) := by
  obtain ⟨size,checked⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨by simpa using eq_of_beq size, ?_⟩
  intro p mem mode
  have joint := paired admit p mem
  rw [List.zip_map_right] at mem
  obtain ⟨⟨m,r⟩,hr,rfl⟩ := List.mem_map.mp mem
  apply viewBody spec m r joint mode
  change m.mutability = .view at mode
  simpa [mode] using List.all_eq_true.mp checked (m,r) hr

theorem bindSource {raw : List Nat} {model : Model} {ds : List (Endpoint State)} {events : List Event}
    {errors : List ErrorDecl}
    (validation : ((parse raw).toOption = some model ∧
      (DSL.Source.Factory.parse raw).toOption.map (fun f => (f.entry.inputs, f.program.contract.abi)) =
        interfaceOf ds events errors ∧
      (DSL.Source.Factory.parse raw).toOption.map (fun f => staticExceptions f.program.contract.methods) =
        some model.staticExceptions) ∧
      (DSL.Source.Factory.parse raw).toOption.map (fun f => checksViews f.program.contract model.rows) = some true)
    (methods : ds = model.rows.map Row.endpoint) (logs : events = model.events)
    (faults : errors = model.errors) : Bound raw model ds events errors := by
  obtain ⟨checked,views⟩ := validation
  refine ⟨checked,methods,logs,faults,?_⟩
  intro f decoded
  have shape := checked.2.1.symm
  rw [decoded, Option.map_some] at shape
  simp [interfaceOf,Option.bind_eq_some_iff] at shape
  obtain ⟨_,ks,_,_,_,_,_,_,_,h⟩ := shape
  have admitted : Admissions f.program.contract.methods ds :=
    entryAll _ _ (ks.trans (congrArg some (congrArg DSL.Interface.functions h)))
  refine ⟨admitted,agrees _ (by simpa [decoded] using checked.2.2),?_⟩
  subst ds
  exact viewAll _ _ admitted (by simpa [decoded] using views)

end HenceSourceBook
