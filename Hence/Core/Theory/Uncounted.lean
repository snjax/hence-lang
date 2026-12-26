import Hence.Core.Theory.Counted
import Hence.Core.Theory.Together
import Hence.Core.Theory.Lives
import Lean

/-! Which tokens a statement about a gain speaks of. `gaps` in Counted.lean says what `h.gain` can miss there, and the report of
`hence theorem` names it. -/
namespace Hence.Core.Theory
open Lean

/-- Every place in `e` where one of `words` stands, with its arguments. A proof can hold one part many times, and each part is read once. -/
private partial def places (words : Name → Bool) (e : Expr) : Array (Name × Array Expr) := ((go e).run ({},#[])).2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × Array (Name × Array Expr)) Unit := do
    if (← get).1.contains e then return
    modify fun (seen,found) => (seen.insert e,found)
    match e with
    | .const n _ => if words n then modify fun (seen,found) => (seen,found.push (n,#[]))
    | .app .. =>
      let args := e.getAppArgs
      match e.getAppFn with
      | .const n _ => if words n then modify fun (seen,found) => (seen,found.push (n,args))
      | f => go f
      args.forM go
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

/-- What a statement gives as the token of a gain. Only these exact forms are known, and everything else is `any`: a form that nobody has
thought of gets every condition, and none is left out. -/
inductive Held where
  /-- `gain` counts all ether, see `Life.conserved`. -/
  | ether
  /-- A field of the contract itself, `h.now.coin` or `h.start.token 0`. The keys of a table have to be constants: a variable could also
      stand for a key that the table does not have. The field at the start is one address, whatever is written there later. -/
  | field (name : Name) (keys : List Nat) (start : Bool := false)
  /-- Another contract of the same history, `h.vault.gain G h.coin.me`. It has another address, see `Together.me_inj`. -/
  | other
  /-- The contract itself, `h.gain G h.me`. -/
  | own
  | any
  deriving BEq, Repr

/-- A gain that a statement speaks of: at which contract, and in which token. Without a name for the specification nobody can look into
its source. -/
structure Sought where
  spec : Option Name
  token : Held
  /-- The gain is one of the words whose arguments are known here. A sum over some calls, for example, is not. -/
  known : Bool := true
  deriving BEq, Repr

/-- Unfolds the definitions of the user at the head, also the abbreviations that `hence_together` makes. The fields of a state are none. -/
private def open_ (env : Environment) (mine : Name → Bool) (e : Expr) : Expr := go 100 e
where
  go : Nat → Expr → Expr
    | 0, e => e
    | k+1, e =>
      let e := e.consumeMData.headBeta
      match e.getAppFn with
      | .const n us =>
        let field := match n.getPrefix with | .str _ s => s == "State" | _ => false
        match if mine n && !field then env.find? n else none with
        | some (.defnInfo d) => go k ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)
        | _ => e
      | _ => e

/-- The history and the place in it of a contract that is one of several, for `Together.life h i`. -/
private def place? (life : Expr) : Option (Expr × Expr) :=
  let args := life.getAppArgs
  if life.getAppFn.isConstOf ``Spec.Together.life && 2 ≤ args.size then some (args[args.size-2]!,args[args.size-1]!) else none

/-- Whether two lives are one contract of one history, or two of one history. `none` if nothing is known. -/
private def sameContract (env : Environment) (mine : Name → Bool) (a b : Expr) : Option Bool :=
  if a == b then some true else match place? (open_ env mine a), place? (open_ env mine b) with
    | some (h,i), some (g,j) =>
      -- Two constructors differ. Another expression could have the value of the other one.
      let made := fun (e : Expr) => (e.constName?.bind env.find?).any (·.isCtor)
      if h != g then none else if i == j then some true else if made i && made j then some false else none
    | _, _ => none

/-- A number, and no other term that prints like one: a file can have an instance of its own, in which `0` is 2. -/
private def number? (e : Expr) : Option Nat := match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat,#[_,.lit (.natVal n),i]) => if i.consumeMData == mkApp (.const ``instOfNatNat []) (.lit (.natVal n)) then some n else none
    | _ => none

/-- Reads the token `t` of a gain at the contract `spec`. `here` says of an expression that it is a state of this contract, and `whose` of
the life of a contract whether it is this one. -/
private def held (env : Environment) (mine : Name → Bool) (spec : Name) (here : Expr → Bool) (whose : Expr → Option Bool) (t : Expr) : Held :=
  let t := open_ env mine t
  let args := t.getAppArgs
  if number? t == some 0 || t.isConstOf ``Spec.ether then .ether else match t.getAppFn with
    | .const n _ =>
      if n.getPrefix == spec.getPrefix ++ `State && (args[0]?.any here) then
        match (args.toList.drop 1).mapM number? with | some ks => .field n ks ((open_ env mine args[0]!).isAppOf ``Spec.Life.start) | none => .any
      else if n == ``Spec.Life.me && args.size == 2 then match whose args[1]! with
        | some true => .own
        | some false => .other
        | none => .any
      else .any
    | _ => .any

/-- The elements of a list that is written out. -/
private partial def elements? (e : Expr) : Option (List Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``List.nil,_) => some []
  | (``List.cons,#[_,a,rest]) => (elements? rest).map (a :: ·)
  | _ => none

/-- The name that `hence_import` gives to the view of a specification. -/
private def model (spec : Name) : Name := spec.getPrefix ++ `model

/-- The tokens of one gain, each with its term, or none if the arguments of this word are not known. For `NoArbitrage` a term is a function of
the state. -/
def heldBy (env : Environment) (mine : Name → Bool) (n : Name) (args : Array Expr) : Option (List (Held × Expr)) :=
  let spec := args[0]?.bind (·.consumeMData.constName?)
  -- `h.gain G t` and `h.gainAfter n G t`
  let one := if n == ``Spec.Life.gain && args.size == 4 then some (args[1]!,args[3]!) else
    if n == ``Spec.Life.gainAfter && args.size == 5 then some (args[1]!,args[4]!) else none
  -- The definitions of these speak of the fields of the state at the end.
  let fields := if [``Spec.NoArbitrage,``Spec.NoArbitrageBy].contains n then args[2]?.bind elements? else
    if n == ``Spec.NoInflation then args[2]?.map ([·]) else none
  match spec, one, fields with
  | some spec, some (life,t), _ =>
    let whose := sameContract env mine life
    -- The fields of another view than that of the import can have any values.
    let here := fun (s : Expr) => let s := open_ env mine s; (s.isAppOfArity ``Spec.Life.now 3 || s.isAppOfArity ``Spec.Life.start 3) &&
      s.getAppArgs[1]!.isConstOf (model spec) && whose s.appArg! == some true
    some [(held env mine spec here whose t,t)]
  | some spec, none, some fs => some <| fs.map fun (f : Expr) => if !args[1]!.isConstOf (model spec) then (.any,f) else match f.consumeMData with
    | .lam _ _ b _ => (held env mine spec (· == Expr.bvar 0) (fun _ => none) b,f)
    | _ => (held env mine spec (· == Expr.bvar 0) (fun _ => none) (.app f (.bvar 0)),f)
  | none, some (_,t), _ => some [(.any,t)]
  | none, none, some fs => some (fs.map (.any,·))
  | _, none, none => none

/-- The gains that some statements speak of. `word` says which names of the engine do so, and `mine` which names are
not the engine's. -/
def sought (env : Environment) (word mine : Name → Bool) (es : List Expr) : List Sought := Id.run do
  let mut found := []
  for e in es do
    for (n,args) in places word e do
      let spec := args[0]?.bind (·.consumeMData.constName?)
      -- A word of the engine that says something about no token still has to be looked at.
      let tokens := (heldBy env mine n args).getD []
      found := (if tokens.isEmpty then [{spec, token := .any, known := false}] else tokens.map fun (t,_) => {spec, token := t}) ++ found
  return found.eraseDups

end Hence.Core.Theory
