import Hence.Core.Theory.Model
import Hence.Core.Theory.Words
import Hence.Core.Theory.Project
import Hence.Core.Spec.Import
import Hence.Core.Spec.Quote

/-!
`hence_import Pool from "Pool.hence"` makes a specification available to
theorems. It defines in the namespace `Pool`

* `spec`, the term that the certificate speaks about, with a proof that the
  source parses to it;
* `State`, a structure with one field for each table, and `view`, the part of a
  state of the specification that the methods can see;
* for a curve `level` of the source, `level.le x A D` for `level(x, A) <= D`, and `ge`, `lt`, `gt`, `eq`;
* `Valid`, what the invariants and types say about a state;
* `model`, all of this as one record. It says that every successful call is a
  `Step`, so a theorem about steps is one about everything that can happen;
* for each method a relation between the state before, the call, its arguments,
  the calls to other contracts with their answers, the state after and the
  results, and a theorem `…_iff` that this is the meaning of the method.

The relations are not written by this command. They are what is left of
`Method.Reads` when it is unfolded for the method, and the proof is the record
of this. So a mistake here can make the command fail, but no relation can be wrong.
-/
namespace Hence.Core.Theory
open Lean Meta Elab Command Term
open Hence.Core.Spec (State Ctx Act Log Table Method Slot)

abbrev LExpr := Lean.Expr

def nat : LExpr := .const ``Nat []
def nats : LExpr := mkApp (.const ``List [0]) nat

/-- A name of a source as a part of a Lean name. -/
def fieldName (t : String) : Name := .mkSimple ("_".intercalate (t.splitOn "."))

def parses (name source : String) (p : Core.Spec) : Bool := match Spec.parseNamed name source with
  | .ok q => decide (q = p)
  | .error _ => false

theorem parses_ok {name source : String} {p : Core.Spec} (h : parses name source p = true) : Spec.parseNamed name source = .ok p := by
  unfold parses at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

/-- The source says `if p`, the specification asks whether the number of `p` is 0. -/
theorem flag_ite {α : Type} {p : Prop} [Decidable p] {h : Decidable ((if p then 1 else 0) = 0)} (a b : α) :
    @ite α ((if p then 1 else 0) = 0) h a b = if p then b else a := by
  by_cases q : p <;> simp [q]

/-! Operations and updates by equations. Unfolded, they would be compared with their value again by the kernel, which opens the
division in `(x + n) / 7` first and then counts up to `n`. The proofs go through `Eq.trans`, as `simp` leaves out a proof by `rfl`. -/
section
open Hence.Core.Spec
variable (x y : Nat) (T : String) (ks : List Nat)
theorem val_add : Op.val .add x y = x + y := .trans rfl rfl
theorem val_sub : Op.val .sub x y = x - y := .trans rfl rfl
theorem val_mul : Op.val .mul x y = x * y := .trans rfl rfl
theorem val_div : Op.val .div x y = x / y := .trans rfl rfl
theorem val_mod : Op.val .mod x y = x % y := .trans rfl rfl
theorem val_pow : Op.val .pow x y = x ^ y := .trans rfl rfl
theorem val_eq : Op.val .eq x y = if x = y then 1 else 0 := .trans rfl rfl
theorem val_lt : Op.val .lt x y = if x < y then 1 else 0 := .trans rfl rfl
theorem val_le : Op.val .le x y = if x ≤ y then 1 else 0 := .trans rfl rfl
theorem plus_add : Delta.plus (.add x) = x := .trans rfl rfl
theorem plus_sub : Delta.plus (.sub x) = 0 := .trans rfl rfl
theorem plus_set : Delta.plus (.set x) = 0 := .trans rfl rfl
theorem plus_solve (k : Choice) : Delta.plus (.solve k) = 0 := .trans rfl rfl
theorem minus_add : Delta.minus (.add x) = 0 := .trans rfl rfl
theorem minus_sub : Delta.minus (.sub x) = x := .trans rfl rfl
theorem minus_set : Delta.minus (.set x) = 0 := .trans rfl rfl
theorem minus_solve (k : Choice) : Delta.minus (.solve k) = 0 := .trans rfl rfl
end

/-- Definitions that disappear. -/
def readers : List Name := [``Spec.Method.Reads,``Spec.Body.Reads,``Spec.Step.Reads,``Spec.Expr.atom,``Spec.Expr.Def,
  ``Spec.Expr.Cond,``Spec.Expr.val,``Spec.Op.Def,``Spec.Defs,``Spec.vals,``Spec.Change.val,``Spec.Change.Def,
  ``Spec.Expr.Says,``Spec.Expr.flag,``Spec.Ctx.get,``Spec.label,``Spec.Let,``Spec.Frame.bind,``Spec.Sized,``Spec.Takes,
  ``Spec.flat,``Spec.Slot.limit,``Spec.Wire.limit,``Spec.Ty.bound,``Spec.Closes,``Spec.Results,
  ``Spec.Clears,``Spec.Clears.ClearOf,``Spec.Update.Clear,``Spec.Update.sets,``Spec.Funded,``Spec.minus,``Spec.Plain,
  ``Spec.inside,``Spec.Entries,``Spec.Each,``Spec.after,``Spec.after.go,``Spec.plus,
  ``Spec.Delta.known,``Spec.Rule.Reads,``Spec.Rule.Compares,``Spec.Types,``Spec.Rules,``Spec.Steps,``Spec.Every,``Spec.pad,
  ``Spec.nobody,``Spec.Finds,``Spec.Step.sums,``Spec.Body.sums,``Spec.Body.splits,``Spec.Body.gives,``Spec.Body.shared,``Spec.Names,``Spec.Possible,``Spec.Solves,``Spec.Sought,``Spec.Better,``Spec.Strictly,``Spec.State.empty,``List.flatMap,``List.replicate,``Option.getD]

/-- Laws of logic and of lists of known length. -/
def cleaners : List Name := [``val_add,``val_sub,``val_mul,``val_div,``val_mod,``val_pow,``val_eq,``val_lt,``val_le,
  ``plus_add,``plus_sub,``plus_set,``plus_solve,``minus_add,``minus_sub,``minus_set,``minus_solve,
  ``true_and,``and_true,``false_and,``and_false,``true_or,``or_true,``false_or,``or_false,
  ``and_self,``or_self,``not_true_eq_false,``not_false_eq_true,``Classical.not_not,``ite_true,``ite_false,``flag_ite,``ite_self,``if_true_left,
  ``eq_self,``ne_eq,``forall_const,``implies_true,``true_implies,``false_implies,``Bool.false_eq_true,
  ``List.all_cons,``List.all_nil,``List.any_cons,``List.any_nil,``Bool.and_true,``Bool.true_and,``Bool.and_false,
  ``Bool.false_and,``Bool.or_true,``Bool.true_or,``Bool.or_false,``Bool.false_or,``Bool.not_true,``Bool.not_false,
  ``List.headD_cons,``List.headD_nil,``List.tail_cons,``List.map_cons,``List.map_nil,``List.flatten_cons,``List.flatten_nil,``List.append_nil,``List.nil_append,``List.cons_append,
  ``List.length_cons,``List.length_nil,``List.getElem?_cons_zero,``List.getElem?_cons_succ,``List.getElem?_nil,``List.find?_cons,
  ``List.find?_nil,``List.cons.injEq,``Nat.zero_add,``Nat.add_zero,``Nat.sub_zero,``Nat.min_self,``beq_self_eq_true,
  ``Spec.steps_iff,``decide_true,``decide_false,``exists_eq_left',``and_assoc,``Nat.zero_le,``exists_const,``imp_self,``exists_false,``Spec.asks_never,``Spec.named_never]

private def context (more : Array LExpr) (also : List Name) : MetaM (Simp.Context × Simprocs) := do
  let mut thms : SimpTheorems := {}
  for n in readers ++ also do thms ← thms.addDeclToUnfold n
  for n in cleaners do
    thms ← thms.addConst n
  for (e,i) in more.zipIdx do thms ← thms.add (.other (.num `more i)) #[] e
  let procs := ((← Simp.getSimprocs).erase ``Nat.reducePow).erase ``reduceCtorEq
  -- Without `ite_congr`: to apply it, Lean evaluates each branch as it was before, with all variables of the method.
  return (← Simp.mkContext {maxSteps := 2000000} (simpTheorems := #[thms]),procs)

theorem ite_instance (α : Type) (c : Prop) (h h' : Decidable c) (a b : α) : @ite α c h a b = @ite α c h' a b := by
  rw [Subsingleton.elim h h']

/-- `simp` rewrites the condition of a choice and keeps the way to decide the old one. This takes the usual one for the
    new condition, so that nothing remains of the old. -/
def usualChoice (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  let (``ite,#[α,c,h,a,b]) := e.getAppFnArgs | return none
  unless e.getAppFn.constLevels! == [1] do return none
  let some h' ← synthInstance? (mkApp (.const ``Decidable []) c) | return none
  if h == h' then return none
  let e' := mkAppN e.getAppFn #[α,c,h',a,b]
  return some (e',mkAppN (.const ``ite_instance []) #[α,c,h,h',a,b])

/-- The smaller of two numbers. -/
def smaller (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  let (``Min.min,#[t,_,a,b]) := e.getAppFnArgs | return none
  unless t.isConstOf ``Nat && !a.hasFVar && !b.hasFVar && !a.hasLooseBVars && !b.hasLooseBVars do return none
  let some x ← Meta.evalNat a | return none
  let some y ← Meta.evalNat b | return none
  if x ≤ y then return some (a,← mkAppM ``Nat.min_eq_left #[← mkDecideProof (← mkAppM ``LE.le #[a,b])])
  return some (b,← mkAppM ``Nat.min_eq_right #[← mkDecideProof (← mkAppM ``LE.le #[b,a])])

/-- A simpler proposition and a proof that it is equivalent. `last` is tried on what is simple already, and the definitions in `also`
    disappear too. -/
def unfold (e : LExpr) (more : Array LExpr) (last : LExpr → MetaM (Option (LExpr × LExpr)) := fun _ => pure none)
    (also : List Name := []) : MetaM (LExpr × LExpr) := do
  let (ctx,procs) ← context more also
  let usual := Simp.mkDefaultMethodsCore #[procs]
  let methods := {usual with post := fun e => do
    -- Not for numbers: that `10^18 * (x + 1)` is not 0, it would show in unary.
    if let (``Eq,#[t,_,_]) := e.getAppFnArgs then
      if !t.isConstOf ``Nat then if let r@(.done _) ← reduceCtorEq e then return r
    if let some (e',h) ← (do return (← usualChoice e) <|> (← smaller e) <|> (← last e)) then return .visit {expr := e',proof? := some h}
    usual.post e}
  let (r,_) ← withTheReader Lean.Core.Context (fun c => {c with maxRecDepth := max c.maxRecDepth 20000}) <|
    Simp.main e ctx (methods := methods)
  let proof ← match r.proof? with | some h => mkAppM ``iff_of_eq #[h] | none => mkAppM ``Iff.refl #[r.expr]
  return (r.expr,← mkExpectedTypeHint proof (mkApp2 (.const ``Iff []) e r.expr))

/-- `Named "x" q` as `∃ x, q x`. -/
def named (e : LExpr) : MetaM LExpr := Core.transform e (post := fun e => do
  match e.getAppFnArgs with
  | (``Spec.Named,#[n,q]) =>
    let .lit (.strVal n) := n | return .continue
    let .lam _ d b i := q | return .continue
    return .done (mkApp2 (.const ``Exists [1]) d (.lam (.mkSimple n) d b i))
  | _ => return .continue)

/-- A comparison with a curve of the source. The curve is `level` in `level.le x A D`, which stands for `level(x, A) <= D`. -/
structure Curve where
  name : Name
  arity : Nat
  /-- The comparison with a variable for each argument, the last one innermost. -/
  body : LExpr

/-- The arguments with which `e` is the comparison. Only equal terms fit. -/
partial def Curve.fits (k : Curve) (e : LExpr) : Option (Array LExpr) := do
  let found ← go k.body e (Array.replicate k.arity none)
  found.mapM id
where
  go (p e : LExpr) (xs : Array (Option LExpr)) : Option (Array (Option LExpr)) := do
    let e := e.consumeMData
    match p with
    | .bvar i =>
      let i := k.arity - 1 - i
      match xs[i]! with
      | none => return xs.set! i (some e)
      | some x => if x == e then return xs else none
    | .app f a =>
      if !p.hasLooseBVars then if p == e then return xs else none
      let .app f' a' := e | none
      go a a' (← go f f' xs)
    | _ => if p == e then return xs else none

/-- Comparisons with a curve get the name that the source gives it. This only folds definitions. -/
def Curve.fold (ks : Array Curve) (e : LExpr) : LExpr :=
  if ks.isEmpty then e else e.replace fun e => do
    unless [``LE.le,``LT.lt,``Eq].any e.isAppOf do none
    ks.findSome? fun k => return mkAppN (.const k.name []) (← k.fits e)

structure Shape where
  /-- The namespace. -/
  root : Name
  spec : Core.Spec
  /-- The fields of the state with their tables. -/
  fields : Array (Name × Table)
  curves : Array Curve := #[]

namespace Shape
variable (x : Shape)

def term : LExpr := .const (x.root ++ `spec) []
def state : LExpr := .const (x.root ++ `State) []
def view (s : LExpr) : LExpr := mkApp (.const (x.root ++ `view) []) s

/-- Entries of the state `s` of the specification as entries of the state `a`. -/
def lift (s a e : LExpr) : LExpr :=
  e.replace fun e => Id.run do
    let .app (.app f T) ks := e | return none
    unless f == s do return none
    let .lit (.strVal T) := T | return none
    let some (n,_) := x.fields.find? (·.2.name == T) | return none
    let some (_,args) := ks.listLit? | return none
    -- a key may contain an entry itself
    return some (mkAppN (mkApp (.const (x.root ++ `State ++ n) []) a) args.toArray)

/-- Until nothing changes, as the keys of an entry can be entries. -/
partial def lifts (s a e : LExpr) : LExpr :=
  let e' := x.lift s a e
  if e' == e then e else lifts s a e'

/-- `∀ t, Beyond … t → …` as `∀ b, …` for the structure `State`. -/
def others (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  let .forallE n d b _ := e | return none
  unless d.isConstOf ``Spec.State do return none
  let .forallE _ far _ _ := b | return none
  let (``Spec.Beyond,#[_,from_,.bvar 0]) := far.getAppFnArgs | return none
  if from_.hasLooseBVars then return none
  withLocalDeclD n d fun t => do
    let .forallE _ far body _ := b.instantiate1 t | return none
    if body.hasLooseBVars then return none
    withLocalDeclD n x.state fun a => do
      let said := (x.lifts t a body).replace fun e => if e == x.view t then some a else none
      if said.containsFVar t.fvarId! then return none
      let q ← mkLambdaFVars #[a] said
      let e' ← mkForallFVars #[a] said
      let proof := mkApp2 (.const (x.root ++ `any_state) []) from_ q
      let left ← mkForallFVars #[t] (← mkArrow far body)
      return some (e',← mkAppM ``propext #[← mkExpectedTypeHint proof (mkApp2 (.const ``Iff []) left e')])

/-- `∃ t, Beyond … t ∧ …` as `∃ b, …` in the same way. -/
def some_ (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  let (``Exists,#[d,.lam n _ b _]) := e.getAppFnArgs | return none
  unless d.isConstOf ``Spec.State do return none
  withLocalDeclD n d fun t => do
    let (``And,#[far,body]) := (b.instantiate1 t).getAppFnArgs | return none
    let (``Spec.Beyond,#[_,from_,to]) := far.getAppFnArgs | return none
    unless to == t && !from_.containsFVar t.fvarId! do return none
    withLocalDeclD n x.state fun a => do
      let said := (x.lifts t a body).replace fun e => if e == x.view t then some a else none
      if said.containsFVar t.fvarId! then return none
      let q ← mkLambdaFVars #[a] said
      let e' ← mkAppM ``Exists #[q]
      let proof := mkApp2 (.const (x.root ++ `some_state) []) from_ q
      return some (e',← mkAppM ``propext #[← mkExpectedTypeHint proof (mkApp2 (.const ``Iff []) e e')])

/-- An entry of a state as a field. With a proof for each entry the kernel never has to compare whole formulas, where it could
    count up to a number of the source. -/
def entry (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  let .app (.app s@(.fvar _) (.lit (.strVal _))) _ := e | return none
  unless (← inferType s).isConstOf ``Spec.State do return none
  let e' := x.lift s (x.view s) e
  if e' == e then return none
  return some (e',← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e'))

/-- All three. -/
def states (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  if let some r ← x.entry e then return some r
  if let some r ← x.others e then return some r
  x.some_ e

end Shape

/-- The first place with this variable, with the term around it. -/
partial def unread (v : FVarId) (e : LExpr) : LExpr :=
  let parts := match e with
    | .app .. => #[e.getAppFn] ++ e.getAppArgs
    | .lam _ d b _ | .forallE _ d b _ => #[d,b]
    | .letE _ d w b _ => #[d,w,b]
    | .mdata _ b | .proj _ _ b => #[b]
    | _ => #[]
  if parts.any (· == .fvar v) then e else match parts.find? (·.containsFVar v) with
    | some x => unread v x
    | none => e

def define (name : Name) (type value : LExpr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl (.defnDecl {name,levelParams := [],type,value,hints := .abbrev,safety := .safe})
  enableRealizationsForConst name

def prove (name : Name) (type value : LExpr) : MetaM Unit := do
  addDecl (.thmDecl {name,levelParams := [],type := ← instantiateMVars type,value := ← instantiateMVars value})

private def strings (n : Name) (xs : List LExpr) : MetaM LExpr := mkListLit (.const n []) xs

/-- The curves of this contract in a source, as definitions. -/
def curves (root : Name) (contract source : String) : MetaM (Array Curve) := do
  let read : Except String Spec.Resolve.Globals := do
    let all ← Spec.Surface.parse source
    let some c := all.find? (·.name == contract) | throw ""
    let rows ← Spec.Resolve.inherit all c
    return (← rows.foldlM (fun b (_,d) => Spec.Resolve.declare b d) {g := ← Spec.Resolve.types rows}).g
  let .ok g := read | return #[]
  let mut out := #[]
  for (f,ps,d,_) in g.curves do
    -- a variable for each number that the curve takes
    let vals : Except String (List (String × Spec.Resolve.Val) × Array Name) := ps.foldlM (init := ([],#[])) fun (vs,ns) p => do
      let shape : Spec.Resolve.Shape ← match p.type with
        | some t => (·.toShape) <$> g.resolve t
        | none => pure ⟨.nat,none⟩
      let count ← shape.set.mapM g.size
      let new := match count with
        | none => #[Name.mkSimple p.name]
        | some n => (Array.range n).map fun k => .mkSimple s!"{p.name}_{k}"
      return (vs ++ [(p.name,⟨shape,(List.range new.size).map fun k => .var (ns.size + k)⟩)],ns ++ new)
    let .ok (vs,ns) := vals | continue
    let names := vs ++ [(d,Spec.Resolve.value .nat (.var ns.size))]
    let given := Spec.Surface.Term.app f (ps.map fun p => .name p.name)
    let .ok (some (l,r)) := g.sides {names,depth := ns.size + 1} Spec.Resolve.fuel given (.name d) | continue
    let ns := ns.push (.mkSimple d)
    for (word,sign,make) in [("le","<=",fun l r => mkAppM ``LE.le #[r,l]),("ge",">=",fun l r => mkAppM ``LE.le #[l,r]),
        ("lt","<",fun l r => mkAppM ``LT.lt #[r,l]),("gt",">",fun l r => mkAppM ``LT.lt #[l,r]),("eq","==",fun l r => mkEq r l)] do
      let name := root ++ .mkSimple f ++ .mkSimple word
      let body ← withLocalDeclD `c (.const ``Spec.Ctx []) fun c => withLocalDeclsD (ns.map fun n => (n,fun _ => pure nat)) fun xs => do
        let values ← mkListLit nat xs.toList
        let val (e : Spec.Expr) := mkAppM ``Spec.Expr.val #[.const ``Spec.State.empty [],c,values,toExpr e]
        let (said,_) ← unfold (← make (← val l) (← val r)) #[]
        unless xs.all (said.containsFVar ·.fvarId!) && !said.containsFVar c.fvarId! do return none
        define name (← mkForallFVars xs (.sort 0)) (← mkLambdaFVars xs said)
        return some (said.abstract xs)
      let some body := body | break
      addDocStringCore name s!"`{f}({", ".intercalate (ps.map (·.name))}) {sign} {d}`"
      out := out.push {name,arity := ns.size,body}
  return out

/-- `spec.tables = …`, so that the term itself does not appear. -/
private def equation (x : Shape) (field : Name) : MetaM LExpr := do
  let lhs := mkApp (.const field []) x.term
  let rhs ← match field with
    | ``Spec.tables => pure (toExpr x.spec.tables)
    | ``Spec.invariants => pure (toExpr x.spec.invariants)
    | _ => pure (toExpr x.spec.events)
  let type ← mkEq lhs rhs
  let name := x.root ++ field.componentsRev.head!
  prove name type (← mkExpectedTypeHint (← mkEqRefl rhs) type)
  return .const name []

/-- Names for the values of these slots, arrays written out. -/
def slotNames (slots : List Slot) (other : String) : Array Name := Id.run do
  let mut out := #[]
  for (s,i) in slots.zipIdx do
    let base := if s.name.isEmpty then (if slots.length = 1 then other else s!"{other}_{i}") else s.name
    match s.count with
    | none => out := out.push (.mkSimple base)
    | some n => for k in [0:n] do out := out.push (.mkSimple s!"{base}_{k}")
  return out

/-- The names of the arguments and of the results of a method, all different and none of those that every relation uses. -/
def callNames (m : Method) : Array Name × Array Name := Id.run do
  let mut used := #[`a,`b,`c,`did,`logs,`h]
  let mut out := #[]
  for names in [slotNames m.inputs "arg",slotNames m.outputs "result"] do
    let mut row := #[]
    for n in names do
      let mut n := n
      while used.contains n do n := n.appendAfter "'"
      used := used.push n
      row := row.push n
    out := out.push row
  return (out[0]!,out[1]!)

def withNats {α} [Inhabited α] (names : Array Name) (k : Array LExpr → TermElabM α) : TermElabM α :=
  withLocalDeclsD (names.map fun n => (n,fun _ => pure nat)) k

/-- `b = true` by compiled code. -/
def computed (b : LExpr) : TermElabM LExpr := do
  let type ← mkEq b (toExpr true)
  Term.withSynthesize <| Term.elabTermEnsuringType (← `(by native_decide)) type

/-- What the types and the invariants say about a state. -/
def validity (x : Shape) (base : Array LExpr) : TermElabM Unit := do
  let stateT := Lean.mkConst ``Spec.State
  let tables := mkApp (.const ``Spec.tables []) x.term
  let distinct ← mkDecideProof (← mkAppM ``List.Nodup #[toExpr (x.spec.tables.map (·.name))])
  let type ← mkAppM ``List.Nodup #[← mkAppM ``List.map #[.const ``Spec.Table.name [],tables]]
  prove (x.root ++ `names) type (← mkExpectedTypeHint distinct type)
  let distinct := .const (x.root ++ `names) []
  withLocalDeclD `s stateT fun s => withLocalDeclD `t stateT fun t => do
    let holds ← mkAppM ``Spec.Holds #[x.term,t]
    let (said,proof) ← unfold holds (base ++ #[← unfolded ``Spec.Holds])
    let said ← named said
    withLocalDeclD `a x.state fun a => do
      let said := (x.lifts t a said).replace fun e => if e == x.view t then some a else none
      if said.containsFVar t.fvarId! then throwError "a part of an invariant has no reading: {unread t.fvarId! said}"
      define (x.root ++ `Valid) (← mkArrow x.state (.sort 0)) (← mkLambdaFVars #[a] said)
    let type := mkApp2 (.const ``Iff []) holds (mkApp (.const (x.root ++ `Valid) []) (x.view t))
    prove (x.root ++ `holds_iff) (← mkForallFVars #[t] type) (← mkLambdaFVars #[t] (← mkExpectedTypeHint proof type))
    let proof := mkApp (.const (x.root ++ `holds_iff) []) t
    withLocalDeclD `tidy (← mkAppM ``Spec.Tidy #[tables,s]) fun tidy => do
      withLocalDeclD `far (← mkAppM ``Spec.Beyond #[tables,s,t]) fun far => do
        let type := mkApp2 (.const ``Iff []) (← mkAppM ``Spec.Valid #[x.term,t]) (mkApp (.const (x.root ++ `Valid) []) (x.view t))
        let proof ← mkAppM ``Iff.trans #[← mkAppM ``Spec.valid_here #[distinct,far,tidy],proof]
        let params := #[s,t,tidy,far]
        prove (x.root ++ `valid_iff) (← mkForallFVars params type) (← mkLambdaFVars params (← mkExpectedTypeHint proof type))
where
  unfolded (n : Name) : MetaM LExpr := do return .const ((← getUnfoldEqnFor? n (nonRec := true)).get!) []

inductive Kind where
  | creation | method | payment

/-- The calls to others, with the states of the import. -/
def Shape.asked (x : Shape) : LExpr := mkApp (.const ``List [0]) (mkApp (.const ``Spec.Asked []) x.state)
def Shape.seen (x : Shape) (xs : LExpr) : MetaM LExpr := do
  mkAppM ``List.map #[← mkAppM ``Spec.Act.seen #[.const (x.root ++ `view) []],xs]

/-- The relation of a method with the proof that it is its meaning. If the method calls nobody, the relation doesn't mention it. -/
def relation (x : Shape) (name : Name) (m : Method) (kind : Kind) (base : Array LExpr) : TermElabM Unit := do
  let first := kind matches .creation
  let alone := m.body.alone
  let stateT := Lean.mkConst ``Spec.State
  let (args,outs) := callNames m
  let nobody := mkApp (.const ``List.nil [0]) (mkApp (.const ``Spec.Asked []) x.state)
  let viewC := Lean.mkConst (x.root ++ `view)
  withLocalDeclD `s stateT fun s => withLocalDeclD `t stateT fun t => withLocalDeclD `c (.const ``Spec.Ctx []) fun c =>
  withNats args fun args => withLocalDeclD `did x.asked fun did =>
  withNats outs fun outs => withLocalDeclD `logs (mkApp (.const ``List [0]) (.const ``Spec.Log [])) fun logs => do
    let from_ := if first then Lean.mkConst ``Spec.State.empty else s
    let method := toExpr m
    let input ← mkListLit nat args.toList
    let o ← mkAppM ``Spec.Outcome.mk #[t,← mkListLit nat outs.toList,logs]
    let (ds,did') := if alone then (nobody,#[]) else (did,#[did])
    let reads ← mkAppM ``Spec.Method.Reads #[viewC,x.term,toExpr first,method,from_,c,input,ds,o]
    let holds := Lean.mkConst (x.root ++ `holds_iff)
    let same ← withLocalDeclD `t stateT fun t => withLocalDeclD `t' stateT fun t' => do
      let type := mkApp2 (.const ``Iff []) (← mkAppM ``Spec.Agree #[t,t',toExpr x.spec.tables]) (← mkEq (x.view t') (x.view t))
      mkLambdaFVars #[t,t'] (← mkExpectedTypeHint (mkApp2 (.const (x.root ++ `same_view) []) t t') type)
    let (said,proof) ← unfold reads (base ++ #[holds,same]) x.states
    let said ← named said
    withLocalDeclD `a x.state fun a => withLocalDeclD `b x.state fun b => do
      let mut said := x.lifts t b said
      said := said.replace fun e => if e == x.view t then some b else if e == x.view s then some a else none
      unless first do said := x.lifts s a said
      for (v,w) in [(t,"new"),(s,"old")] do
        if said.containsFVar v.fvarId! then
          throwError "{name}: a part of the {w} state has no reading: {unread v.fvarId! said}"
      let params := (if first then #[] else #[a]) ++ #[c] ++ args ++ did' ++ #[b] ++ outs ++ #[logs]
      define (x.root ++ name) (← mkForallFVars params (.sort 0)) (← mkLambdaFVars params (Curve.fold x.curves said))
    let here (ds : Array LExpr) := mkAppN (.const (x.root ++ name) [])
      ((if first then #[] else #[x.view s]) ++ #[c] ++ args ++ ds ++ #[x.view t] ++ outs ++ #[logs])
    let params := (if first then #[] else #[s]) ++ #[t,c] ++ args ++ did' ++ outs ++ #[logs]
    let says := mkApp2 (.const ``Iff []) reads (here did')
    prove (x.root ++ name.appendAfter "_says") (← mkForallFVars params says) (← mkLambdaFVars params (← mkExpectedTypeHint proof says))
    let tables := mkApp (.const ``Spec.tables []) x.term
    let actsT := mkApp (.const ``List [0]) (.const ``Spec.Act [])
    withLocalDeclD `xs actsT fun xs => do
    withLocalDeclD `tidy (← mkAppM ``Spec.Tidy #[tables,from_]) fun tidy => do
    withLocalDeclD `last (← mkAppM ``Spec.Beyond #[tables,from_,t]) fun last => do
    let acts := if alone then mkApp (.const ``List.nil [0]) (.const ``Spec.Act []) else xs
    withLocalDeclD `far (← mkAppM ``Spec.Far #[x.term,from_,acts]) fun far => do
      let left ← match kind with
        | .creation => mkAppM ``Spec.create #[x.term,c,input]
        | .method => mkAppM ``Spec.enter #[x.term,s,c,← mkAppM ``Spec.Input.method #[toExpr m.canonical,input]]
        | .payment => mkAppM ``Spec.enter #[x.term,s,c,.const ``Spec.Input.plain []]
      let left ← mkAppM ``Spec.Flow.Goes #[left,acts,o]
      let same := Lean.mkConst (x.root ++ `same_view)
      let closed := Lean.mkConst (x.root ++ `closed)
      let meaning ← match kind with
        | .creation => mkAppOptM ``Spec.created_iff #[x.term,c,x.state,viewC,same,input,acts,o,closed,tidy,last,far]
        | .method => do
          let found ← computed (← mkAppM ``Spec.names #[x.term,toExpr m.canonical,method])
          mkAppOptM ``Spec.named_iff #[x.term,c,s,x.state,viewC,same,method,toExpr m.canonical,input,acts,o,closed,found,tidy,last,far]
        | .payment => do
          let some_ ← mkAppM ``Option.some #[method]
          let found ← mkExpectedTypeHint (← mkEqRefl some_) (← mkEq (mkApp (.const ``Spec.receive []) x.term) some_)
          mkAppOptM ``Spec.plain_iff #[x.term,c,s,x.state,viewC,same,method,acts,o,closed,found,tidy,last,far]
      let seen ← if alone then pure #[] else pure #[← x.seen xs]
      let says := mkAppN (.const (x.root ++ name.appendAfter "_says") [])
        ((if first then #[] else #[s]) ++ #[t,c] ++ args ++ seen ++ outs ++ #[logs])
      let middle ← mkAppM ``Spec.Method.Reads #[viewC,x.term,toExpr first,method,from_,c,input,if alone then nobody else seen[0]!,o]
      let meaning ← mkExpectedTypeHint meaning (mkApp2 (.const ``Iff []) left middle)
      let proof ← mkAppM ``Iff.trans #[meaning,says]
      let params := (if first then #[] else #[s]) ++ #[t,c] ++ args ++ (if alone then #[] else #[xs]) ++ outs ++ #[logs,tidy,last] ++
        (if alone then #[] else #[far])
      let proof ← if alone then pure (proof.replaceFVar far (← mkAppOptM ``Spec.far_none #[x.term,from_])) else pure proof
      let type := mkApp2 (.const ``Iff []) left (here seen)
      prove (x.root ++ name.appendAfter "_iff") (← mkForallFVars params type) (← mkLambdaFVars params (← mkExpectedTypeHint proof type))

/-- From the reading of a method with any lists of arguments, results and calls to its case in `Step` or `Created`. -/
def dispatch (x : Shape) (name : Name) (m : Method) (kind : Kind) (type : Name) (word : String) (s c ds o : LExpr) : MetaM LExpr := do
  let first := kind matches .creation
  let method := toExpr m
  let viewC := Lean.mkConst (x.root ++ `view)
  let get (f : Name) := mkApp (.const f []) o
  let after := x.view (get ``Spec.Outcome.state)
  let full := type == `Answers
  let goal (ds args vs : LExpr) := mkAppN (.const (x.root ++ type) [])
    ((if first then #[c] else #[x.view s,c,toExpr word]) ++ (if full then #[args] else #[]) ++ #[ds,after] ++ if full then #[vs] else #[])
  let slots (f : Name) : MetaM LExpr := mkAppM ``Spec.flat #[mkApp (.const f []) method]
  let ins ← slots ``Spec.Method.inputs
  let outs ← slots ``Spec.Method.outputs
  let reads (ds args results : LExpr) : MetaM LExpr := do
    mkAppM ``Spec.Method.Reads #[viewC,x.term,toExpr first,method,s,c,args,ds,
      ← mkAppM ``Spec.Outcome.mk #[get ``Spec.Outcome.state,results,get ``Spec.Outcome.logs]]
  let (argNames,outNames) := callNames m
  let numbers (ns : Array Name) := ns.map fun n => (n,fun (_ : Array LExpr) => (pure nat : MetaM LExpr))
  let whole (ds args : LExpr) := mkAppM ``Spec.Method.Reads #[viewC,x.term,toExpr first,method,s,c,args,ds,o]
  -- with the numbers one by one
  let split (ds args r i j : LExpr) : MetaM LExpr := do
    let inner ← withLocalDeclsD (numbers argNames) fun as => do
      let given ← mkListLit nat as.toList
      let q ← withLocalDeclD `vs nats fun vs => do mkLambdaFVars #[vs] (← mkArrow (← reads ds given vs) (goal ds given vs))
      let last ← withLocalDeclsD (numbers outNames) fun rs => do
        withLocalDeclD `h (← reads ds given (← mkListLit nat rs.toList)) fun h => do
          let did := if m.body.alone then #[] else #[ds]
          let params := (if first then #[] else #[s]) ++ #[get ``Spec.Outcome.state,c] ++ as ++ did ++ rs ++ #[get ``Spec.Outcome.logs]
          let said ← mkAppM ``Iff.mp #[mkAppN (.const (x.root ++ name.appendAfter "_says") []) params,h]
          let known := (if first then #[] else #[x.view s]) ++ #[after,c] ++ did ++ as ++ rs ++ #[get ``Spec.Outcome.logs,said]
          mkLambdaFVars (rs.push h) (mkAppN (.const (x.root ++ type ++ name) []) known)
      let last ← mkExpectedTypeHint last (← mkAppM ``Spec.SpreadOver #[outs,q])
      mkLambdaFVars as (← mkAppOptM ``Spec.sized_spread #[outs,get ``Spec.Outcome.values,q,j,last])
    let q ← withLocalDeclD `vs nats fun vs => do mkLambdaFVars #[vs] (← mkArrow (← reads ds vs (get ``Spec.Outcome.values)) (goal ds vs (get ``Spec.Outcome.values)))
    let inner ← mkExpectedTypeHint inner (← mkAppM ``Spec.SpreadOver #[ins,q])
    return mkApp (← mkAppOptM ``Spec.sized_spread #[ins,args,q,i,inner]) r
  withLocalDeclD `args nats fun args => do
  withLocalDeclD `r (← whole ds args) fun r => do
  withLocalDeclD `i (← mkAppM ``Spec.Sized #[ins,args]) fun i => do
  withLocalDeclD `j (← mkAppM ``Spec.Sized #[outs,get ``Spec.Outcome.values]) fun j => do
    unless m.body.alone do return ← mkLambdaFVars #[args,r,i,j] (← split ds args r i j)
    let nobody := mkApp (.const ``List.nil [0]) (mkApp (.const ``Spec.Asked []) x.state)
    let go ← withLocalDeclD `r (← whole nobody args) fun r => do mkLambdaFVars #[r] (← split nobody args r i j)
    let quiet ← mkEq (mkApp (.const ``Spec.Body.alone []) (mkApp (.const ``Spec.Method.body []) method)) (toExpr true)
    let quiet ← mkExpectedTypeHint (← mkEqRefl (toExpr true)) quiet
    let motive ← withLocalDeclD `ds x.asked fun ds => mkLambdaFVars #[ds] (goal ds args (get ``Spec.Outcome.values))
    mkLambdaFVars #[args,r,i,j] (← mkAppOptM ``Spec.alone_case #[x.term,toExpr first,c,s,x.state,viewC,method,quiet,args,ds,o,motive,r,go])

/-- `created`, `stepped` and `answered`: every successful creation and every successful call is a case of these types. -/
def complete (x : Shape) (methods : List (Name × Method)) (pay : Option Method) : TermElabM Unit := do
  let closed := Lean.mkConst (x.root ++ `closed)
  let viewC := Lean.mkConst (x.root ++ `view)
  let same := Lean.mkConst (x.root ++ `same_view)
  let actsT := mkApp (.const ``List [0]) (.const ``Spec.Act [])
  let empty := Lean.mkConst ``Spec.State.empty
  let state (o : LExpr) := mkApp (.const ``Spec.Outcome.state []) o
  withLocalDeclD `c (.const ``Spec.Ctx []) fun c => withLocalDeclD `xs actsT fun xs =>
  withLocalDeclD `o (.const ``Spec.Outcome []) fun o => do
  let ds ← x.seen xs
  withLocalDeclD `fair (← mkAppM ``Spec.Fair #[x.term,xs]) fun fair => do
    withLocalDeclD `args nats fun args => do
      withLocalDeclD `h (← mkAppM ``Spec.Flow.Goes #[← mkAppM ``Spec.create #[x.term,c,args],xs,o]) fun h => do
        let all ← mkAppOptM ``Spec.create_cases #[x.term,c,x.state,viewC,same,args,xs,o,closed,fair,h]
        let case ← dispatch x `create x.spec.creation .creation `Created "" empty c ds o
        let proof := mkAppN case #[args,← mkAppM ``And.left #[all],← mkAppM ``And.left #[← mkAppM ``And.right #[all]],
          ← mkAppM ``And.right #[← mkAppM ``And.right #[all]]]
        let type := mkAppN (.const (x.root ++ `Created) []) #[c,ds,x.view (state o)]
        let params := #[c,args,xs,o,fair,h]
        prove (x.root ++ `created) (← mkForallFVars params type) (← mkLambdaFVars params (← mkExpectedTypeHint proof type))
    withLocalDeclD `s (.const ``Spec.State []) fun s => withLocalDeclD `i (.const ``Spec.Input []) fun i => do
    withLocalDeclD `valid (← mkAppM ``Spec.Valid #[x.term,s]) fun valid => do
    withLocalDeclD `h (← mkAppM ``Spec.Flow.Goes #[← mkAppM ``Spec.enter #[x.term,s,c,i],xs,o]) fun h => do
     -- once without the arguments and the results, and once with them
     for (type,proved) in [(`Step,`stepped),(`Answers,`answered)] do
      let full := type == `Answers
      let goal (word args : LExpr) := mkAppN (.const (x.root ++ type) [])
        (#[x.view s,c,word] ++ (if full then #[args] else #[]) ++ #[ds,x.view (state o)] ++ if full then #[mkApp (.const ``Spec.Outcome.values []) o] else #[])
      let string := Lean.mkConst ``String
      let goals ← withLocalDeclD `n string fun n => withLocalDeclD `args nats fun args => mkLambdaFVars #[n,args] (goal n args)
      let sized (f : Name) (m l : LExpr) : MetaM LExpr := do mkAppM ``Spec.Sized #[← mkAppM ``Spec.flat #[mkApp (.const f []) m],l]
      let values := mkApp (.const ``Spec.Outcome.values []) o
      let methodT := Lean.mkConst ``Spec.Method
      let reads (m args : LExpr) := mkAppM ``Spec.Method.Reads #[viewC,x.term,toExpr false,m,s,c,args,ds,o]
      let each ← withLocalDeclD `m methodT fun m => withLocalDeclD `args nats fun args => do
        let hyps ← mkArrow (← reads m args)
          (← mkArrow (← sized ``Spec.Method.inputs m args) (← mkArrow (← sized ``Spec.Method.outputs m values) (goal (mkApp (.const ``Spec.Method.called []) m) args)))
        mkLambdaFVars #[m] (← mkForallFVars #[args] hyps)
      let mut proof ← mkAppOptM ``Spec.each_nil #[each]
      for (n,m) in methods.reverse do
        let word := m.called
        let case ← dispatch x n m .method type word s c ds o
        let called := mkApp (.const ``Spec.Method.called []) (toExpr m)
        let same ← computed (← mkDecide (← mkEq called (toExpr word)))
        let q ← withLocalDeclD `n string fun n => withLocalDeclD `args nats fun args => do
          let hyps ← mkArrow (← reads (toExpr m) args) (← mkArrow (← sized ``Spec.Method.inputs (toExpr m) args)
            (← mkArrow (← sized ``Spec.Method.outputs (toExpr m) values) (goal n args)))
          mkLambdaFVars #[n] (← mkForallFVars #[args] hyps)
        let case ← mkExpectedTypeHint case (q.beta #[toExpr word])
        let case ← mkAppOptM ``Spec.called_case #[q,called,toExpr word,← mkAppM ``of_decide_eq_true #[same],case]
        proof ← mkAppOptM ``Spec.each_cons #[each,toExpr m,none,← mkExpectedTypeHint case (each.beta #[toExpr m]),proof]
      let none_ ← mkListLit nat []
      let paid ← withLocalDeclD `m methodT fun m => do
        mkLambdaFVars #[m] (← mkArrow (← reads m none_) (← mkArrow (← sized ``Spec.Method.outputs m values) (goal (toExpr "receive") none_)))
      let payment ← match pay with
        | none => mkAppOptM ``Spec.each_none #[paid]
        | some m => do
          let case ← dispatch x `receive m .payment type "receive" s c ds o
          let case ← withLocalDeclD `r (← reads (toExpr m) none_) fun r => do
            withLocalDeclD `j (← sized ``Spec.Method.outputs (toExpr m) values) fun j => do
              let fits ← mkExpectedTypeHint (.const ``True.intro []) (← sized ``Spec.Method.inputs (toExpr m) none_)
              mkLambdaFVars #[r,j] (case.beta #[none_,r,fits,j])
          mkAppOptM ``Spec.each_some #[paid,toExpr m,← mkExpectedTypeHint case (paid.beta #[toExpr m])]
      let whole ← mkAppOptM ``Spec.enter_answers #[x.term,c,s,x.state,viewC,same,i,xs,o,goals,closed,valid,fair,h,proof,payment]
      let params := #[s,c,i,xs,o,valid,fair,h]
      let goal := goal (mkApp (.const ``Spec.Input.name []) i) (mkApp (.const ``Spec.Input.args []) i)
      prove (x.root ++ proved) (← mkForallFVars params goal) (← mkLambdaFVars params (← mkExpectedTypeHint whole goal))

/-- What the import itself defines. -/
private def taken : List String := ["source","spec","parsed","State","view","raw","tables","invariants","events","same_view","any_state","some_state",
  "names","Valid","holds_iff","valid_iff","create","Created","created","closed","shut","Step","stepped","Answers","answered","model","receive"]

/-- Different names for the methods. One that differs from an earlier one only in its arguments gets a number, and one that is
    called like something else in the import gets a prime. -/
def methodNames (ms : List Method) : List (Name × Method) := Id.run do
  let all (n : String) := [n,n ++ "_says",n ++ "_iff"]
  let mut used := taken ++ all "create" ++ all "receive"
  let mut out := #[]
  for m in ms do
    let same := out.filter fun (y : Name × Method) => y.2.name == m.name
    let mut n := if same.isEmpty then m.name else s!"{m.name}_{same.size+1}"
    while (all n).any used.contains do n := n ++ "'"
    used := all n ++ used
    out := out.push (Name.mkSimple n,m)
  return out.toList

private def arrow (n : Nat) (last : TSyntax `term) : CommandElabM (TSyntax `term) :=
  n.foldM (fun _ _ t => `(Nat → $t)) last

/-- All that `hence_import` makes of a source. Errors stand at `path`. -/
def importText (name : Ident) (text : String) (spec : Core.Spec) (path : Syntax) : CommandElabM Unit := do
  let every := spec.creation :: spec.methods ++ spec.receive.toList
  if let some m := every.find? fun m => !m.body.closed spec.tables then
    throwErrorAt path "line {m.line}: {m.name} writes to a place that the state does not declare"
  elabCommand (← `(namespace $name))
  let root := (← getCurrNamespace)
  try
    elabCommand (← `(def $(mkIdent `source) : String := $(quote text)))
    liftTermElabM do
      let name := root ++ `spec
      let type := Lean.mkConst ``Core.Spec
      let value := toExpr spec
      addAndCompile (.defnDecl {name,levelParams := [],type,value,hints := .regular 0,safety := .safe})
      enableRealizationsForConst (root ++ `spec)
    elabCommand (← `(theorem $(mkIdent `parsed) : Spec.parseNamed $(quote spec.name) $(mkIdent `source) = .ok $(mkIdent `spec) :=
      parses_ok (by native_decide)))
    let fields := spec.tables.toArray.map fun t => (fieldName t.name,t)
    let ids := fields.map fun (n,_) => mkIdent n
    let types ← fields.mapM fun (_,t) => do arrow t.keys.length (← `(Nat))
    let state := mkIdent `State
    elabCommand (← `(structure $state where $[$ids:ident : $types]*))
    let values ← fields.mapM fun (_,t) => do
      let ks := (Array.range t.keys.length).map fun i => mkIdent (.mkSimple s!"k{i}")
      if ks.isEmpty then `(s $(quote t.name) []) else `(fun $ks* => s $(quote t.name) [$ks,*])
    elabCommand (← `(def $(mkIdent `view) ($(mkIdent `s) : Spec.State) : $state :=
      let s := $(mkIdent `s); ⟨$values,*⟩))
    let raws ← fields.foldrM (init := ← `(0)) fun (n,t) rest => do
      let ks ← (Array.range t.keys.length).mapM fun i => `(ks[$(quote i)]?.getD 0)
      `(if T = $(quote t.name) then $(mkIdent (`_root_ ++ root ++ `State ++ n)) b $ks* else $rest)
    elabCommand (← `(def $(mkIdent `raw) ($(mkIdent `b) : $state) : Spec.State :=
      let b := $(mkIdent `b); fun T ks => $raws))
    let x : Shape := {root,spec,fields,curves := ← liftTermElabM (curves root spec.name text)}
    let methods := methodNames spec.methods
    liftTermElabM do
      discard <| #[``Spec.tables,``Spec.invariants,``Spec.events].mapM fun f => equation x f
    let tables := mkIdent `tables
    elabCommand (← `(theorem $(mkIdent `same_view) (t t' : Spec.State) :
        Spec.Agree t t' ($(mkIdent `spec)).tables ↔ $(mkIdent `view) t' = $(mkIdent `view) t := by
      simp [$tables:ident,Spec.Agree,Spec.Each,$(mkIdent `view):ident,funext_iff]))
    elabCommand (← `(theorem $(mkIdent `any_state) (s : Spec.State) (q : $state → Prop) :
        (∀ t, Spec.Beyond ($(mkIdent `spec)).tables s t → q ($(mkIdent `view) t)) ↔ ∀ b, q b :=
      Spec.any_state (raw := $(mkIdent `raw)) (fun s b => by
        cases b; simp [$tables:ident,Spec.over,$(mkIdent `view):ident,$(mkIdent `raw):ident]) s q))
    elabCommand (← `(theorem $(mkIdent `some_state) (s : Spec.State) (q : $state → Prop) :
        (∃ t, Spec.Beyond ($(mkIdent `spec)).tables s t ∧ q ($(mkIdent `view) t)) ↔ ∃ b, q b :=
      Spec.some_state (raw := $(mkIdent `raw)) (fun s b => by
        cases b; simp [$tables:ident,Spec.over,$(mkIdent `view):ident,$(mkIdent `raw):ident]) s q))
    liftTermElabM do
      let base := #[`tables,`invariants,`events].map fun n => Lean.mkConst (root ++ n)
      validity x base
      let closed ← computed (mkApp (.const ``Spec.closed []) x.term)
      prove (x.root ++ `closed) (← inferType closed) closed
      -- every method has the time limit for itself
      let read (n : Name) (m : Method) (kind : Kind) := withCurrHeartbeats <| tryCatchRuntimeEx (relation x n m kind base) fun e => do
        if e.isInterrupt then throw e
        let ways := if e.isMaxHeartbeat || e.isMaxRecDepth || (e.toMessageData.hasTag (·==`runtime.maxHeartbeats)) then m!" It has too many ways through it, or is too long." else m!""
        throwErrorAt path "line {m.line}: {n} could not be read.{ways}\n{e.toMessageData}"
      read `create spec.creation .creation
      for (n,m) in methods do read n m .method
      if let some m := spec.receive then read `receive m .payment
    -- a successful creation, and one successful call of anybody
    let asked : Term ← `(List (Spec.Asked $state))
    let case (n : Name) (m : Method) (type : Name) : CommandElabM (TSyntax ``Lean.Parser.Command.ctor) := do
      let (ins,outs) := callNames m
      let (ins,outs) := (ins.map mkIdent,outs.map mkIdent)
      let numbers ← (ins ++ outs).mapM fun i => `(bracketedBinder| {$i : Nat})
      let [a,b,c,did,logs] := [`a,`b,`c,`did,`logs].map (mkIdent ·) | unreachable!
      let rel := mkIdent (`_root_ ++ root ++ n)
      let alone := m.body.alone
      let calls ← `(bracketedBinder| {$did : $asked})
      let binders := (if alone then #[] else #[calls]) ++ numbers
      let given : Array Ident := #[c] ++ ins ++ (if alone then #[] else #[did]) ++ #[b] ++ outs ++ #[logs]
      let given := if type == `Created then given else #[a] ++ given
      let said := Syntax.mkApp rel (given.map fun i => ⟨i.raw⟩)
      let word := if n == `receive then "receive" else m.called
      let list : Term ← if alone then `(([] : $asked)) else `($did)
      if type == `Created then
        `(Lean.Parser.Command.ctor| | $(mkIdent n):ident {$b : $state} {$c : Spec.Ctx} $binders*
          {$logs : List Spec.Log} ($(mkIdent `h) : $said) : $(mkIdent type) $c $list $b)
      else if type == `Answers then
        `(Lean.Parser.Command.ctor| | $(mkIdent n):ident {$a $b : $state} {$c : Spec.Ctx} $binders*
          {$logs : List Spec.Log} ($(mkIdent `h) : $said) : $(mkIdent type) $a $c $(quote word) [$ins,*] $list $b [$outs,*])
      else
        `(Lean.Parser.Command.ctor| | $(mkIdent n):ident {$a $b : $state} {$c : Spec.Ctx} $binders*
          {$logs : List Spec.Log} ($(mkIdent `h) : $said) : $(mkIdent type) $a $c $(quote word) $list $b)
    let ctors ← (methods.toArray ++ (spec.receive.map (`receive,·)).toArray).mapM fun (n,m) => case n m `Step
    let answers ← (methods.toArray ++ (spec.receive.map (`receive,·)).toArray).mapM fun (n,m) => case n m `Answers
    let first ← case `create spec.creation `Created
    elabCommand (← `(inductive $(mkIdent `Created) : Spec.Ctx → $asked → $state → Prop where $first:ctor))
    elabCommand (← `(inductive $(mkIdent `Step) : $state → Spec.Ctx → String → $asked → $state → Prop where $ctors*))
    elabCommand (← `(inductive $(mkIdent `Answers) : $state → Spec.Ctx → String → List Nat → $asked → $state → List Nat → Prop where $answers*))
    liftTermElabM <| complete x methods spec.receive
    let own (n : Name) := mkIdent (`_root_ ++ root ++ n)
    elabCommand (← `(abbrev $(mkIdent `model) : Spec.Model $(mkIdent `spec) where
      State := $(own `State)
      view := $(own `view)
      Valid := $(own `Valid)
      Created := $(own `Created)
      Step := $(own `Step)
      Answers := $(own `Answers)
      closed := $(own `closed)
      same := $(own `same_view)
      valid_iff := $(own `holds_iff)
      created := $(own `created) _ _ _ _
      stepped := $(own `stepped) _ _ _ _ _
      answered := $(own `answered) _ _ _ _ _))
    elabCommand (← `(attribute [instance] $(mkIdent `model)))
    if Spec.shut spec then
      elabCommand (← `(instance $(mkIdent `shut):ident : Spec.OneCallAtATime $(mkIdent `spec) := ⟨by native_decide⟩))
  finally
    elabCommand (← `(end $name))

/-- `hence_import Pool from "Pool.hence"` takes the contract `Pool` of this file, and no other one. With `hence_import ThreePool as Pool from …`
the contract `ThreePool` is called `Pool` here. The path is seen from the file with the command. -/
syntax (name := henceImport) "hence_import " ident (&" as " ident)? " from " str : command

@[command_elab henceImport, inherit_doc henceImport] def elabImport : CommandElab := fun stx => do
  let (contract,label,path) := (stx[1],stx[2],stx[4])
  let name : Ident := ⟨if label.getNumArgs == 0 then contract else label[1]⟩
  let root := (← getCurrNamespace) ++ name.getId
  if (← getEnv).contains (root ++ `spec) || (← getEnv).contains (root ++ `source) then
    throwErrorAt name "{name.getId} is already the name of another import. Give this one a name of its own, for example: hence_import {contract.getId} as {name.getId}2 from {path}"
  let (text,spec) ← source ⟨contract⟩ name ⟨path⟩
  importText name text spec path

end Hence.Core.Theory
