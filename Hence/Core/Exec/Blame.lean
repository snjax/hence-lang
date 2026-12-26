import Hence.Core.Exec.Commit
import Hence.Core.Spec.Export
import Hence.Core.Tactic

/-!
What an open condition about the final state means for the author of a contract: the invariant that a call may break, or
the `= ?` that several numbers satisfy, with the numbers of a counterexample in the names of the source.

This is a report. An error stays the same error, so no proof depends on anything here.
-/
namespace Hence.Core.Verify.Blame
open Lean Meta Elab.Tactic
open Core.Tactic (lit?)

/-- The kinds of a message and of its parts. -/
private partial def tags : MessageData → List Name
  | .tagged n m => n :: tags m
  | .withContext _ m | .withNamingContext _ m | .nest _ m | .group m | .ofOriginatingSyntax _ m => tags m
  | .compose a b => tags a ++ tags b
  | _ => []

/-- Whether an error comes with a counterexample. -/
def hasExample (m : MessageData) : Bool := (tags m).any (· matches .num `hence.example _)

/-- What `saying` has added to an error, as fields of the report. -/
def about (m : MessageData) : List (String × Json) :=
  let texts := (tags m).filterMap fun | .str `hence.about text => some text | _ => none
  match texts.head?.map Json.parse with
  | some (.ok (.obj fields)) => fields.toList
  | _ => []

/-- A term for given numbers of its unknowns. -/
private partial def number? (known : Expr → Option Nat) (e : Expr) : Option Nat :=
  known e <|> lit? e <|> match e.getAppFnArgs with
  | (``EVM.modulus,#[]) => some (2^256)
  | (``ite,#[_,c,_,a,b]) => do if ← truth? c then number? known a else number? known b
  | (f,#[_,_,_,_,a,b]) => do
    let (a,b) := (← number? known a,← number? known b)
    match f with
    | ``HAdd.hAdd => some (a+b) | ``HSub.hSub => some (a-b) | ``HMul.hMul => some (a*b)
    | ``HDiv.hDiv => some (a/b) | ``HMod.hMod => some (a%b) | ``HXor.hXor => some (a^^^b)
    | ``HPow.hPow => if a.log2*b > 8192 then none else some (a^b)
    | _ => none
  | _ => none
where
  truth? (c : Expr) : Option Bool := match c.getAppFnArgs with
    | (``Not,#[a]) => do return !(← truth? a)
    | (``And,#[a,b]) => do return (← truth? a) && (← truth? b)
    | (``Or,#[a,b]) => do return (← truth? a) || (← truth? b)
    | (``Eq,#[_,a,b]) => do return (← number? known a) == (← number? known b)
    | (``LE.le,#[_,_,a,b]) => do return (← number? known a) ≤ (← number? known b)
    | (``LT.lt,#[_,_,a,b]) => do return (← number? known a) < (← number? known b)
    | _ => none

/-- One commit: the state before it and the state that the code leaves. -/
structure Scene where
  spec : Core.Spec
  inputs : List Spec.Slot
  /-- The constructor, before which all tables are empty. -/
  first : Bool
  before : Expr
  after : Expr

/-- What is in question. -/
inductive Matter where
  /-- One of these invariants after the call. -/
  | kept (of : List Spec.Invariant)
  /-- Whether there is another solution for these entries, each a table with its keys. -/
  | only (places : List (Expr × Expr))
  /-- Whether the code's final state has the changes `updates` of the source. The code computes some fields from an
  invariant, so if such a field does not get its value, the changes of the source break the invariant. -/
  | booked (updates : List Expr)
  /-- Whether `ether` covers after the call what the source says. `total` is what the sum in it was before, if it is one. -/
  | covered (owed : Spec.Owed) (ether : Expr) (total : Option Expr)

/-- An entry of a table as the source writes it, its keys as numbers and its value. -/
private structure Entry where
  name : String
  table : String
  keys : Option (List Nat)
  value : Option Nat

private def ambient : List (String × String) := [("sender","caller"),("callvalue","paid"),("timestamp","now"),("owner","self")]

private def Scene.called (x : Scene) (lctx : LocalContext) (e : Expr) : Option String := do
  let name := ((← lctx.find? (← e.fvarId?)).userName.eraseMacroScopes).toString
  if let some said := ambient.lookup name then return said
  match (Spec.flat x.inputs).countP (·.name == name) with
  | 0 => none
  | 1 => name
  | _ => s!"{name}[?]"

private def Scene.entry (x : Scene) (lctx : LocalContext) (known : Expr → Option Nat) (T ks : Expr) (value : Option Nat) :
    Option Entry := do
  let .lit (.strVal table) := T | none
  let (_,ks) ← ks.listLit?
  let names := ks.map fun k => (x.called lctx k <|> (number? known k).map toString).getD "?"
  return {name := table ++ if ks.isEmpty then "" else s!"[{", ".intercalate names}]", table, keys := ks.mapM (number? known), value}

/-- The entries as a state. Those that no fact mentions count as zero. -/
private def state (es : List Entry) : Spec.State := fun T ks =>
  ((es.find? fun e => e.table == T && e.keys == some ks).bind (·.value)).getD 0

/-- Whether a rule holds after the call. It is not decided for a rule about all entries of a table. -/
private def keeps? (s t : Spec.State) : Spec.Rule → Option Bool
  | .holds p => some (p.eval t Spec.nobody [] == some 1)
  | .grows n d => do
    return (← n.eval s Spec.nobody [])*(← d.eval t Spec.nobody []) ≤ (← n.eval t Spec.nobody [])*(← d.eval s Spec.nobody [])
  | _ => none

private def Scene.possible (x : Scene) (s t : Spec.State) : Bool :=
  x.spec.invariants.all fun i => match i.rule with
    | .grows .. => x.first || keeps? s t i.rule != some false
    | r => keeps? s t r != some false

/-- The entries after the changes of the source, and the tables of those that the source leaves open. `old` has the
value before, and `code` the one that the code leaves. -/
private def Scene.booked (x : Scene) (lctx : LocalContext) (known : Expr → Option Nat) (old code : Entry → Option Nat)
    (updates : List Expr) : Option (List Entry × List String) := do
  let steps ← updates.mapM fun u => do
    let (``Spec.Update.mk,#[T,ks,d]) := u.getAppFnArgs | none
    let e ← x.entry lctx known T ks none
    let _ ← e.keys
    let delta : Spec.Delta ← match d.getAppFnArgs with
      | (``Spec.Delta.set,#[v]) => .set <$> number? known v
      | (``Spec.Delta.add,#[v]) => .add <$> number? known v
      | (``Spec.Delta.sub,#[v]) => .sub <$> number? known v
      | (``Spec.Delta.solve,_) => some (.solve .only)
      | _ => none
    return (e,delta)
  let mut done : List Entry := []
  let mut open_ : List String := []
  for (e,_) in steps do
    if done.any fun d => d.table == e.table && d.keys == e.keys then continue
    let ds := (steps.filter fun (d,_) => d.table == e.table && d.keys == e.keys).map (·.2)
    if Spec.solved ds then
      done := done ++ [{e with value := some (← code e)}]
      open_ := e.table :: open_
    else done := done ++ [{e with value := some (Spec.result ds (← old e))}]
  return (done,open_)

/-- The fields of the report. Numbers that do not show what they should are left out. -/
private def Scene.describe (x : Scene) (lctx : LocalContext) (values : Array (Expr × Nat)) (sampled found : Bool) : Matter → Json := fun m =>
  let known := fun e => (values.find? (·.1 == e)).map (·.2)
  let read := fun (e : Expr) => if e.getAppNumArgs == 2 && e.getAppFn.isFVar then some (e.getAppFn,e.getArg! 0,e.getArg! 1) else none
  let given := fun (which : Expr → Bool) => values.toList.filterMap fun (e,n) => do
    let (s,T,ks) ← read e
    if which s then x.entry lctx known T ks (some n) else none
  let before := given (· == x.before)
  let left := if !x.after.isAppOfArity ``Spec.State.puts 2 then [] else
    (((x.after.getArg! 1).listLit?.map (·.2)).getD []).filterMap fun p => do
      let (``Prod.mk,#[_,_,T,p]) := p.getAppFnArgs | none
      let (``Prod.mk,#[_,_,ks,v]) := p.getAppFnArgs | none
      x.entry lctx known T ks (number? known v)
  let same := fun (a b : Entry) => a.table == b.table && (a.name == b.name || a.keys.isSome && a.keys == b.keys)
  let old := fun (e : Entry) => if x.first then some 0 else (before.find? (same e)).bind (·.value)
  let source := match m with
    | .booked us => x.booked lctx known old (fun e => (left.find? (same e)).bind (·.value)) us
    | _ => none
  let written := (source.map (·.1)).getD left
  let rows := written.map (fun e => (e.table,e.name,old e,e.value)) ++
    (before.filter fun e => !written.any (same e)).map fun e => (e.table,e.name,e.value,e.value)
  let (s,t) := (state (if x.first then [] else before),state (written ++ before))
  -- numbers in the form of `hence prove`, as text, since many readers of JSON round large ones
  let text := fun (n : Option Nat) => match n with | some n => Json.str (toString n) | none => .null
  let call := values.toList.filterMap fun (e,n) => do
    let name ← x.called lctx e
    -- nothing mentions the rest
    if n == 0 && ambient.any (·.2 == name) && name != "caller" then none else some (name,n)
  -- who calls always belongs to a call, also if any caller does
  let call := if call.any (·.1 == "caller") then call else call ++ [("caller",0)]
  let numbers := fun (ok : Bool) (reads : String → Bool) (more : List Json) => if !found || !ok || !(x.first || x.possible s s) then Json.null else Json.mkObj [
    ("call",.arr (call.map fun (name,n) => .arr #[.str name,text (some n)]).toArray),
    -- a field that stays the same matters only if the rules read it
    ("state",Json.arr ((rows.filterMap fun (T,name,a,b) =>
      if a == b && a.isSome && !reads T then none
      else some (Json.arr #[.str name,text a,text b])) ++ more).toArray),
    ("sampled",sampled)]
  let used := fun (is : List Spec.Invariant) T => is.any fun i => i.rule.reads T || i.rule.sums? T
  match m with
  | .covered o ether total =>
    let n := number? known ether
    let ok := match o.due with
      | .value e => match e.eval t Spec.nobody [], n with | some v, some n => n < v | _, _ => false
      | .sum .. => n.isSome   -- not decided here, the proof has named it
    let example_ := numbers ok (fun T => match o.due with
      | .value e | .sum _ e => e.reads T) (total.toList.map fun e => .arr #[.str (o.amount x.spec),text (number? known e),.null])
    Json.mkObj [("owes",Json.mkObj [("line",o.line),("condition",.str (o.print x.spec)),("ether",if ok && found then text n else .null)]),
      ("example",example_)]
  | .kept is =>
    let broken := is.filter fun i => keeps? s t i.rule != some false
    let guilty := is.filter fun i => keeps? s t i.rule == some false
    -- a rule about all entries of a table is not decided here, the proof has named it
    let ok := !guilty.isEmpty || broken.any fun i => (keeps? s t i.rule).isNone
    let is := if found && !guilty.isEmpty then guilty else is
    Json.mkObj [("invariants",.arr (is.map fun i => Json.mkObj [("line",i.line),
      ("condition",.str ((Spec.Claim.mk i.line i.rule []).print x.spec))]).toArray),("example",numbers ok (used is) [])]
  | .booked _ =>
    let guilty := x.spec.invariants.filter fun i => keeps? s t i.rule == some false &&
      !((source.map (·.2)).getD []).any i.rule.reads
    let shown := numbers (source.isSome && !guilty.isEmpty) (used guilty) []
    if shown.isNull then .null else Json.mkObj [("invariants",.arr (guilty.map fun i => Json.mkObj [("line",i.line),
      ("condition",.str ((Spec.Claim.mk i.line i.rule []).print x.spec))]).toArray),("example",shown)]
  | .only places =>
    let other := given fun s => s != x.before && s.fvarId?.any fun h => (lctx.find? h).any (·.userName.eraseMacroScopes == `t')
    let t' := state (other ++ before)
    let fields := places.filterMap fun (T,ks) => do
      let e ← x.entry lctx known T ks none
      return (e,(written.find? (same e)).bind (·.value),(other.find? (same e)).bind (·.value))
    let differ := fields.filter fun (_,a,b) => a.isSome && b.isSome && a != b
    let ok := found && !differ.isEmpty && x.possible s t && x.possible s t'
    Json.mkObj [("unknown",.arr ((if ok then differ else fields).map fun (e,a,b) => Json.mkObj [("field",.str e.name),
      ("values",if ok then .arr #[text a,text b] else .null)]).toArray),("example",numbers ok (used x.spec.invariants) [])]

/-- Runs a part of the proof. If it fails, the error says what was in question. -/
def saying {α : Type} (x : Scene) (m : Matter) (run : TacticM α) : TacticM α := do
  let lctx ← getLCtx
  tryCatchRuntimeEx run fun e => do
    let .error ref message := e | throw e
    unless (about message).isEmpty do throw e
    let examples := (← (← Core.Tactic.Undecided.store).get).examples
    let found := (tags message).findSome? fun | .num `hence.example n => examples[n]? | _ => none
    let (at_,values,sampled) := found.getD (lctx,#[],false)
    let said := x.describe at_ values sampled found.isSome m
    if said.isNull then throw e
    let text := said.compress
    let told := MessageData.tagged (.str `hence.about text) message
    -- the kind of the outermost part tells others that the budget is used up
    throw <| .error ref (if e.isRuntime then .tagged message.stripNestedTags.kind told else told)

end Hence.Core.Verify.Blame
