import Hence.DSL.Fixed.Source
import Hence.DSL.Guards
import Hence.DSL.Service.Stages
import Hence.DSL.Fixed.BalanceRules
import Hence.IR.Auto.Batch.AccountTransfers
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Reduce
import Lean.Meta.Transform

/- Specialize the closed denotation for Fixed inference. Delivery checks
definitional equality against Row.endpoint, independently of this code. -/
open Hence DSL.Fixed

namespace HenceSourceBook
open Lean Meta

deriving instance Lean.ToExpr for DSL.Source.Program
deriving instance Lean.ToExpr for DSL.Source.Factory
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

private def bytes (id : Ident) : Elab.Term.TermElabM (List Nat) := do
  let raw ← Elab.Term.elabTerm id none
  let some nums ← getListLitOf? (← zetaReduce (← whnf raw)) getNatValue? | throwError "expected literal bytes"
  return nums.toList

elab "book_factory% " raw:ident : term => do
  match DSL.Source.Factory.parse (← bytes raw) with
  | .ok f => return toExpr f
  | .error why => throwError "{why}"

private def proposal (id : Ident) : Elab.Term.TermElabM Model := do
  match parse (← bytes id) with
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
    (faults : errors = model.errors)
    (factory : DSL.Source.Factory) (input : (DSL.Source.Factory.parse raw).toOption = some factory)
    (bodies : Initiates factory ∧ Writers factory.program.contract factory.program.contract.methods ds) :
    Bound raw model ds events errors := by
  obtain ⟨checked,views⟩ := validation
  refine ⟨checked,methods,logs,faults,?_⟩
  intro f decoded
  have shape := checked.2.1.symm
  rw [decoded, Option.map_some] at shape
  simp [interfaceOf,Option.bind_eq_some_iff] at shape
  obtain ⟨_,ks,_,_,_,_,_,_,_,h⟩ := shape
  have admitted : Admissions f.program.contract.methods ds :=
    entryAll _ _ (ks.trans (congrArg some (congrArg DSL.Interface.functions h)))
  have eq := Option.some.inj (input.symm.trans decoded)
  subst factory
  refine ⟨admitted,agrees _ (by simpa [decoded] using checked.2.2),?_,bodies⟩
  subst ds
  exact viewAll _ _ admitted (by simpa [decoded] using views)

end HenceSourceBook

namespace HenceSourceBook
/- Symbolic replay of source rules and the generated endpoints. Splits mirror
   Solidity input widths and simultaneous-write alias classes. They depend on
   lowered operations, never source names or the order of checks and effects. -/
def moved (bal : Nat → Nat) (a b n k : Nat) : Nat :=
  let debited := fun i => if i = a then bal a - n else bal i
  if k = b then debited b + n else debited k

theorem paymentCases (s : State) (a b n : Nat) (prev : sumsTo s.balances s.supply)
    (size : s.supply < 2^256) (src : a < 2^160) (dst : b < 2^160) :
    (n ≤ s.balances a ∧ transferUnits s.balances a b n = some (moved s.balances a b n) ∧
      sumsTo (moved s.balances a b n) s.supply) ∨
    (s.balances a < n ∧ transferUnits s.balances a b n = none) := by
  by_cases h : n ≤ s.balances a
  · have debit : DSL.Checked.sub (s.balances a) n = some (s.balances a - n) := ite_eq_left h
    have room := IR.Auto.Batch.Accounts.Sum.credit prev size src b n _ debit
    have eq : transferUnits s.balances a b n = some (moved s.balances a b n) := by
      simp [transferUnits,debit,DSL.Checked.add,room]
      rfl
    exact .inl ⟨h,eq,sumsTo.transfer prev src dst _ eq⟩
  · exact .inr ⟨Nat.lt_of_not_ge h,by simp [transferUnits,DSL.Checked.sub,h]⟩

theorem liftNone {α : Type} : (liftM (none : Option α) : Flow α) = .fail := rfl
theorem liftSome {α : Type} (x : α) : (liftM (some x) : Flow α) = .done x := rfl

section
open DSL

/- Compute a sufficient uniqueness condition on the updates in the actual plan.
   All known keys are fixed by their equations. One unknown is fixed by the
   sum if the total is also a known key. No distinct-owner assumption is used. -/
def holes : List Update → List Key
  | [] => []
  | .unknown k :: us => k :: holes us
  | _ :: us => holes us

def determined (c : Contract) (us : List Update) : Bool :=
  match holes us with
  | [] => true
  | [.field f _] => c.invariants.any fun
    | .sum name (.scalar _) => name == f
    | _ => false
  | _ => false

theorem holeMem {k : Key} {us : List Update} (h : Update.unknown k ∈ us) : k ∈ holes us := by
  induction us with
  | nil => contradiction
  | cons u us ih =>
    cases u <;> simp [holes] at * <;> grind

theorem oneResult (p : Plan) (c : Contract) (s : DSL.State) (det : determined c p.updates = true) :
    OnlySolution p c s := by
  intro a b ha hb
  unfold Plan.realizes at ha hb
  cases h : p.result <;> simp only [h] at ha hb
  case failure => exact ha.symm.trans hb
  obtain ⟨ea,ia⟩ := ha
  obtain ⟨eb,ib⟩ := hb
  unfold determined at det
  split at det
  · next no =>
    exact funext fun k => ea.agree eb (fun h => by simpa [no] using holeMem h)
  · next f addr one =>
    have same : ∀ (k : Key), k ≠ .field f addr → b k = a k := fun k ne =>
      eb.agree ea fun h => ne (by simpa [one] using holeMem h)
    obtain ⟨r,mem,checks⟩ := List.any_eq_true.mp det
    split at checks <;> try contradiction
    next _ name supply =>
    have sameName := eq_of_beq checks
    subst name
    obtain ⟨x,xa,ta⟩ := ia.2 _ mem
    obtain ⟨y,yb,tb⟩ := ib.2 _ mem
    simp [Expr.eval,same (.scalar supply) (by simp)] at xa yb
    subst x y
    obtain ⟨n,tn,totals⟩ := ta.update (owner := addr) (b := b)
      (fun i ne => same _ (by simp [Ne.symm ne]))
    rw [tn.unique tb] at totals
    exact funext fun k => by
      by_cases atHole : k = .field f addr
      · subst k
        exact Nat.add_left_cancel totals
      · exact (same k atHole).symm
  · contradiction

end

/- Delay the relational equation until the key is known. Expanding the
   full Equation.holds match before alias splitting is exponential. -/
macro "book_equations" : tactic =>
  `(tactic| (
    intro k
    cases k <;> simp [readAt,DSL.empty,DSL.equation,DSL.Update.target,singleBalance,moved,bne_iff_ne]
    all_goals (repeat' split) <;> simp [DSL.Equation.holds] <;> grind))

macro "book_issue" : tactic =>
  `(tactic| (
    intro msg n owner fit
    refine ⟨⟨n, singleBalance msg.sender n,fun _ _ => 0⟩,?_,⟨by decide +kernel,by decide +kernel,?_,?_,?_⟩,?_⟩
    · simp [init,boot,DSL.Fixed.accepts,Field.layout,Atom.accepts,fit,applyArgs,Atom.decode,Field.decode,Pure.pure]
    · simpa [DSL.Ty.fits] using owner
    · simpa [DSL.Signature.accepts,DSL.Ty.fits] using fit
    · simp [DSL.Method.execute,DSL.Signature.accepts,DSL.Ty.fits,fit,List.foldlM_cons,DSL.Frame.step,
            DSL.enabled,DSL.Frame.apply,DSL.Expr.eval,DSL.Expr.key,DSL.Change.update,DSL.Frame.close,
            DSL.underfunded,DSL.Equation.underfunded,DSL.equation,DSL.Update.target,
            DSL.Method.outputValue,DSL.Expr.output,DSL.Plan.realizes,DSL.Contract.invariant,
            DSL.Invariant.holdsAt,readAt]
      constructor
      · book_equations
      · simpa [DSL.FieldTotal,readAt] using (BalanceRules.issued (supply := n) owner).1
    · intro p hp
      simp [DSL.Method.execute,DSL.Signature.accepts,DSL.Ty.fits,fit,List.foldlM_cons,DSL.Frame.step,
            DSL.enabled,DSL.Frame.apply,DSL.Expr.eval,DSL.Expr.key,DSL.Change.update] at hp
      subst p
      apply oneResult
      rfl))

macro "book_simp" : tactic =>
  `(tactic| (
    simp (config := {decide := true}) [*,requireOr,ErrorDecl.accepts,DSL.Fixed.accepts,
    Atom.accepts,DSL.Frame.fail,DSL.Failure.fromNotice,finiteDebit,DSL.Checked.sub,liftNone,liftSome,
    DSL.Method.execute,DSL.Signature.accepts,DSL.Ty.fits,List.foldlM_cons,DSL.Frame.step,DSL.enabled,
    DSL.Frame.apply,DSL.Expr.eval,DSL.Expr.key,DSL.Change.update,DSL.Frame.close,DSL.wireArgs,
    DSL.underfunded,DSL.Equation.underfunded,DSL.equation,DSL.Update.target,DSL.Method.outputValue,
    DSL.Expr.output,DSL.Plan.realizes,DSL.Contract.invariant,DSL.Invariant.holdsAt,readAt,applyArgs,
    ackAction,action,Atom.decode,Field.decode,Field.layout,Pure.pure,Bind.bind,Flow.bind,Flow.replay,
    observed,DSL.Outcome.logs,after,Row.barrier,barrier,List.find?,List.take]))

macro "book_run" : tactic =>
  `(tactic| (
    first
      | exact oneResult _ _ _ (by rfl)
      | refine ⟨oneResult _ _ _ (by rfl),?_⟩))

macro "book_grant" : tactic =>
  `(tactic| (
    intro s msg args prev size limits sender ok
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [DSL.Signature.accepts,DSL.Ty.fits] at ok
    obtain ⟨ha,hb⟩ := ok
    simp only [Nat.reducePow] at sender
    book_simp
    all_goals (book_run; exact ⟨by book_equations,by simpa [DSL.FieldTotal,readAt] using prev.1⟩)))

macro "book_permission " s:ident msg:ident x:ident b:ident : tactic =>
  `(tactic| (
    have credit := (by assumption : ∀ a d, ($s).limits a d < 2^256) $x ($msg).sender
    simp only [Nat.reducePow] at credit
    by_cases max : ($s).limits $x ($msg).sender = 2^256-1
    all_goals simp only [Nat.reducePow,Nat.reduceSub] at max
    all_goals first
      | have isMax : ($s).limits $x ($msg).sender = 2^256-1 := max
        have allowed : $b ≤ 2^256-1 := by omega
        simp only [Nat.reducePow,Nat.reduceSub] at allowed
        have noShortfall := Nat.not_lt.mpr allowed
      | by_cases allowed : $b ≤ ($s).limits $x ($msg).sender
        all_goals first
          | have noShortfall := Nat.not_lt.mpr allowed
          | have badLimit := Nat.lt_of_not_ge allowed))

macro "book_payment " s:ident x:term:max a:ident b:ident src:ident dst:ident
    prev:ident size:ident permission:tacticSeq : tactic =>
  `(tactic| (
    have funded : ($s).balances $x < 2^256 := Nat.lt_of_le_of_lt (($prev).1.bound $x) $size
    simp only [Nat.reducePow] at funded
    rcases paymentCases $s $x $a $b $prev $size $src $dst with
      ⟨good,pay,hSum⟩ | ⟨bad,pay⟩
    all_goals
      first
        | have low := Nat.not_lt.mpr good
        | have low := Nat.not_le.mpr bad
      by_cases alias : $x = $a
      all_goals first | have other := Ne.symm alias | subst $a
      all_goals $permission
    all_goals book_simp
    all_goals book_run
    all_goals
      constructor
      · book_equations
      · simpa [DSL.FieldTotal,readAt, *] using hSum.1))

macro "book_move" : tactic =>
  `(tactic| (
    intro s msg args prev size limits sender ok
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [DSL.Signature.accepts,DSL.Ty.fits] at ok
    obtain ⟨ha,hb⟩ := ok
    simp only [Nat.reducePow] at sender
    book_payment s (msg.sender) a b sender ha prev size skip))

macro "book_delegated" : tactic =>
  `(tactic| (
    intro s msg args prev size limits sender ok
    rcases args with _ | ⟨x, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;>
      simp [DSL.Signature.accepts,DSL.Ty.fits] at ok
    obtain ⟨hx,ha,hb⟩ := ok
    simp only [Nat.reducePow] at sender
    book_payment s x a b hx ha prev size book_permission s msg x b))

open Lean Elab Tactic in
syntax "book_bodies " ident ident (&"static" ident)? : tactic
open Lean Elab Tactic in
elab_rules : tactic
| `(tactic| book_bodies $raw:ident $table:ident $[static $metadata:ident]?) => withMainContext do
  let model ← proposal raw
  if let some desc := metadata then
    evalTactic (← `(tactic| (unfold $table $desc; dsimp only [Statics])))
  else
    evalTactic (← `(tactic| (unfold $table; constructor)))
    evalTactic (← `(tactic| book_issue))
    evalTactic (← `(tactic| dsimp only [Writers]))
  for r in model.rows do
    evalTactic (← `(tactic| constructor))
    let discharge ← match r.op with
      | .grant => `(tactic| (right; book_grant))
      | .move => `(tactic| (right; book_move))
      | .delegated _ => `(tactic| (right; book_delegated))
      | _ => `(tactic| (left; rfl))
    evalTactic (← `(tactic| focus $discharge:tactic))
  evalTactic (← `(tactic| exact True.intro))

end HenceSourceBook
