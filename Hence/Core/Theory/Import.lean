import Hence.Core.Theory.Unknown
import Hence.Core.Spec.Import
import Hence.Core.Exec.Verify

/-!
`hence_import Pool from "Pool.hence"` makes a specification available to
theorems. It defines in the namespace `Pool`

* `spec`, the term that the certificate speaks about, with a proof that the
  source parses to it;
* `State`, a structure with one field for each table, and `view`, the part of a
  state of the specification that the methods can see;
* `Valid`, what the invariants and types say about a state;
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

private def nat : LExpr := .const ``Nat []
private def nats : LExpr := mkApp (.const ``List [0]) nat

/-- A name of a source as a part of a Lean name. -/
def fieldName (t : String) : Name := .mkSimple ("_".intercalate (t.splitOn "."))

/-- Definitions that disappear. -/
def readers : List Name := [``Spec.Method.Reads,``Spec.Body.Reads,``Spec.Step.Reads,``Spec.Expr.atom,``Spec.Expr.Def,
  ``Spec.Expr.Cond,``Spec.Expr.val,``Spec.Op.val,``Spec.Op.Def,``Spec.Defs,``Spec.vals,``Spec.Change.val,``Spec.Change.Def,
  ``Spec.Expr.Says,``Spec.Expr.flag,``Spec.Ctx.get,``Spec.label,``Spec.Let,``Spec.Frame.bind,``Spec.Sized,``Spec.Takes,
  ``Spec.flat,``Spec.Slot.limit,``Spec.Wire.limit,``Spec.Ty.bound,``Spec.Closes,``Spec.Results,
  ``Spec.Clears,``Spec.Clears.ClearOf,``Spec.Update.Clear,``Spec.Update.sets,``Spec.Funded,``Spec.minus,``Spec.Plain,
  ``Spec.inside,``Spec.Entries,``Spec.Each,``Spec.after,``Spec.after.go,``Spec.plus,``Spec.Delta.plus,``Spec.Delta.minus,
  ``Spec.Delta.known,``Spec.Rule.Reads,``Spec.Rule.Compares,``Spec.Types,``Spec.Rules,``Spec.Steps,``Spec.Every,``Spec.pad,
  ``Spec.nobody,``Spec.Finds,``Spec.Possible,``Spec.Solves,``Spec.Asked,``Spec.Better,``Spec.Strictly,``Spec.State.empty,``List.flatMap,``List.replicate,``Option.getD]

/-- Laws of logic and of lists of known length. -/
def cleaners : List Name := [``true_and,``and_true,``false_and,``and_false,``true_or,``or_true,``false_or,``or_false,
  ``and_self,``or_self,``not_true_eq_false,``not_false_eq_true,``ite_true,``ite_false,``ite_self,``if_true_left,
  ``eq_self,``ne_eq,``forall_const,``implies_true,``true_implies,``false_implies,``Bool.false_eq_true,``reduceCtorEq,
  ``List.all_cons,``List.all_nil,``List.any_cons,``List.any_nil,``Bool.and_true,``Bool.true_and,``Bool.and_false,
  ``Bool.false_and,``Bool.or_true,``Bool.true_or,``Bool.or_false,``Bool.false_or,``Bool.not_true,``Bool.not_false,
  ``List.headD_cons,``List.headD_nil,``List.tail_cons,``List.map_cons,``List.map_nil,``List.flatten_cons,``List.flatten_nil,``List.append_nil,``List.nil_append,``List.cons_append,
  ``List.length_cons,``List.length_nil,``List.getElem?_cons_zero,``List.getElem?_cons_succ,``List.getElem?_nil,``List.find?_cons,
  ``List.find?_nil,``List.cons.injEq,``Nat.zero_add,``Nat.add_zero,``Nat.sub_zero,``Nat.min_self,``beq_self_eq_true,
  ``Spec.steps_iff,``decide_true,``decide_false,``exists_eq_left',``and_assoc,``Nat.zero_le,``exists_const,``imp_self]

private def context (more : Array LExpr) : MetaM (Simp.Context × Simprocs) := do
  let mut thms : SimpTheorems := {}
  for n in readers do thms ← thms.addDeclToUnfold n
  for n in cleaners do
    if n == ``reduceCtorEq then continue
    thms ← thms.addConst n
  for (e,i) in more.zipIdx do thms ← thms.add (.other (.num `more i)) #[] e
  let procs := (← Simp.getSimprocs).erase ``Nat.reducePow
  return (← Simp.mkContext {maxSteps := 2000000} (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems),procs)

/-- A simpler proposition and a proof that it is equivalent. `last` is tried on what is simple already. -/
def unfold (e : LExpr) (more : Array LExpr) (last : LExpr → MetaM (Option (LExpr × LExpr)) := fun _ => pure none) :
    MetaM (LExpr × LExpr) := do
  let (ctx,procs) ← context more
  let usual := Simp.mkDefaultMethodsCore #[procs]
  let methods := {usual with post := fun e => do
    if let some (e',h) ← last e then return .visit {expr := e',proof? := some h}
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

structure Shape where
  /-- The namespace. -/
  root : Name
  spec : Core.Spec
  /-- The fields of the state with their tables. -/
  fields : Array (Name × Table)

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

end Shape

def define (name : Name) (type value : LExpr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl (.defnDecl {name,levelParams := [],type,value,hints := .abbrev,safety := .safe})
  enableRealizationsForConst name

def prove (name : Name) (type value : LExpr) : MetaM Unit := do
  addDecl (.thmDecl {name,levelParams := [],type := ← instantiateMVars type,value := ← instantiateMVars value})

private def strings (n : Name) (xs : List LExpr) : MetaM LExpr := mkListLit (.const n []) xs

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
private def slotNames (slots : List Slot) (other : String) : Array Name := Id.run do
  let mut out := #[]
  for (s,i) in slots.zipIdx do
    let base := if s.name.isEmpty then (if slots.length = 1 then other else s!"{other}_{i}") else s.name
    match s.count with
    | none => out := out.push (.mkSimple base)
    | some n => for k in [0:n] do out := out.push (.mkSimple s!"{base}_{k}")
  return out

/-- The names of the arguments and of the results of a method, all different and none of those that every relation uses. -/
private def callNames (m : Method) : Array Name × Array Name := Id.run do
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

private def withNats {α} [Inhabited α] (names : Array Name) (k : Array LExpr → TermElabM α) : TermElabM α :=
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
      if said.containsFVar t.fvarId! then throwError "a part of an invariant has no reading\n{said}"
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

/-- The relation of a method with the proof that it is its meaning. -/
def relation (x : Shape) (name : Name) (m : Method) (first : Bool) (base : Array LExpr) : TermElabM Unit := do
  let stateT := Lean.mkConst ``Spec.State
  let (args,outs) := callNames m
  withLocalDeclD `s stateT fun s => withLocalDeclD `t stateT fun t => withLocalDeclD `c (.const ``Spec.Ctx []) fun c =>
  withNats args fun args => withLocalDeclD `did (mkApp (.const ``List [0]) (.const ``Spec.Act [])) fun xs =>
  withNats outs fun outs => withLocalDeclD `logs (mkApp (.const ``List [0]) (.const ``Spec.Log [])) fun logs => do
    let from_ := if first then Lean.mkConst ``Spec.State.empty else s
    let tables := mkApp (.const ``Spec.tables []) x.term
    let tidyT ← mkAppM ``Spec.Tidy #[tables,from_]
    let farT ← mkAppM ``Spec.Beyond #[tables,from_,t]
    withLocalDeclD `tidy tidyT fun tidy => withLocalDeclD `far farT fun far => do
      let method := toExpr m
      let input ← mkListLit nat args.toList
      let o ← mkAppM ``Spec.Outcome.mk #[t,← mkListLit nat outs.toList,logs]
      let reads ← mkAppM ``Spec.Method.Reads #[x.term,toExpr first,method,from_,c,input,xs,o]
      let here := mkAppN (.const (x.root ++ `valid_iff) []) #[from_,t,tidy,far]
      let far' ← mkExpectedTypeHint far (← mkAppM ``Spec.Beyond #[toExpr x.spec.tables,from_,t])
      let best ← withLocalDeclD `us (mkApp (.const ``List [0]) (.const ``Spec.Update [])) fun us => do
        let inT ← mkEq (← mkAppM ``Spec.inside #[tables,us]) (toExpr true)
        withLocalDeclD `h inT fun h => do
          mkLambdaFVars #[us,h] (← mkAppOptM ``Spec.best_here
            #[x.term,toExpr first,us,from_,t,Lean.mkConst (x.root ++ `names),far,tidy,h])
      let holds := Lean.mkConst (x.root ++ `holds_iff)
      let same ← withLocalDeclD `t stateT fun t => withLocalDeclD `t' stateT fun t' => do
        let type := mkApp2 (.const ``Iff []) (← mkAppM ``Spec.Agree #[t,t',toExpr x.spec.tables]) (← mkEq (x.view t') (x.view t))
        mkLambdaFVars #[t,t'] (← mkExpectedTypeHint (mkApp2 (.const (x.root ++ `same_view) []) t t') type)
      let (said,proof) ← unfold reads (base ++ #[far',here,best,holds,same]) x.others
      let said ← named said
      withLocalDeclD `a x.state fun a => withLocalDeclD `b x.state fun b => do
        let mut said := x.lifts t b said
        said := said.replace fun e => if e == x.view t then some b else if e == x.view s then some a else none
        unless first do said := x.lifts s a said
        for (v,w) in [(t,"new"),(s,"old")] do
          if said.containsFVar v.fvarId! then
            throwError "{name}: a part of the {w} state has no reading\n{said}"
        let before := if first then #[] else #[a]
        let params := before ++ #[c] ++ args ++ #[xs,b] ++ outs ++ #[logs]
        define (x.root ++ name) (← mkForallFVars params (.sort 0)) (← mkLambdaFVars params said)
      let left ← if first then mkAppM ``Spec.create #[x.term,c,input]
        else mkAppM ``Spec.enter #[x.term,s,c,← mkAppM ``Spec.Input.method #[toExpr m.canonical,input]]
      let left ← mkAppM ``Spec.Flow.Goes #[left,xs,o]
      let right := mkAppN (.const (x.root ++ name) [])
        ((if first then #[] else #[x.view s]) ++ #[c] ++ args ++ #[xs,x.view t] ++ outs ++ #[logs])
      let meaning ← if first then mkAppOptM ``Spec.create_reads #[x.term,c,input,xs,o] else do
        let found ← computed (← mkAppM ``Spec.names #[x.term,toExpr m.canonical,method])
        mkAppM ``Spec.enter_named #[found,s,c,input,xs,o]
      let proof ← mkAppM ``Iff.trans #[meaning,proof]
      let type := mkApp2 (.const ``Iff []) left right
      let params := (if first then #[] else #[s]) ++ #[t,c] ++ args ++ #[xs] ++ outs ++ #[logs,tidy,far]
      prove (x.root ++ name.appendAfter "_iff") (← mkForallFVars params type)
        (← mkLambdaFVars params (← mkExpectedTypeHint proof type))

/-- Different names for the methods, also if some of them differ only in their arguments. -/
def methodNames (ms : List Method) : List (Name × Method) := Id.run do
  let mut out := #[]
  for m in ms do
    let same := out.filter (fun (y : Name × Method) => y.2.name == m.name)
    let n := if same.isEmpty then m.name else s!"{m.name}_{same.size+1}"
    out := out.push (Name.mkSimple n,m)
  return out.toList

private def arrow (n : Nat) (last : TSyntax `term) : CommandElabM (TSyntax `term) :=
  n.foldM (fun _ _ t => `(Nat → $t)) last

/-- The path is seen from the file with the command. -/
elab "hence_import " name:ident " from " path:str : command => do
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let files ← Spec.Import.readFiles (folder / path.getString)
  let (spec,joined) ← match Spec.Import.parseFiles files with
    | .ok r => pure r
    | .error (f,line,text) => throwErrorAt path "{f}:{line}: {text}"
  elabCommand (← `(namespace $name))
  let root := (← getCurrNamespace)
  try
    elabCommand (← `(def $(mkIdent `source) : String := $(quote joined.text)))
    elabCommand (← `(core_spec $(mkIdent `spec) := $(mkIdent `source)))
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
    let x : Shape := {root,spec,fields}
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
    liftTermElabM do
      let base := #[`tables,`invariants,`events].map fun n => Lean.mkConst (root ++ n)
      validity x base
      relation x `create spec.creation true base
      for (n,m) in methods do relation x n m false base
    -- one successful call of anybody
    let act := mkIdent ``Spec.Act
    let ctors ← methods.toArray.mapM fun (n,m) => do
      let (ins,outs) := callNames m
      let (ins,outs) := (ins.map mkIdent,outs.map mkIdent)
      let binders ← (ins ++ outs).mapM fun i => `(bracketedBinder| {$i : Nat})
      let [a,b,c,did,logs] := [`a,`b,`c,`did,`logs].map (mkIdent ·) | unreachable!
      `(Lean.Parser.Command.ctor| | $(mkIdent n):ident {$a $b : $state} {$c : Spec.Ctx} {$did : List $act} $binders*
          {$logs : List Spec.Log} ($(mkIdent `h) : $(mkIdent (`_root_ ++ root ++ n)) $a $c $ins* $did $b $outs* $logs) :
          $(mkIdent `Step) $a $c $did $b)
    elabCommand (← `(inductive $(mkIdent `Step) : $state → Spec.Ctx → List $act → $state → Prop where $ctors*))
  finally
    elabCommand (← `(end $name))

end Hence.Core.Theory
