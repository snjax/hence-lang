import Hence.Core.Theory.Uncounted

/-! A gain looks at one token in the whole history. If the state decides which token a statement means, the statement says nothing about the
tokens that it would have meant before. So the report asks here what can decide it. The answer is never "this form is not known": where the
reading does not get to the end, anything can. The same holds for the contract whose gain it is.

Only this decides nothing: a constant, a field at the start, a field that no method writes, the address of a contract that the statement names, and
a variable of the statement that no part of it ties to anything else. Whatever else reads a history can tell all of it, also a word that
does not exist yet. -/
namespace Hence.Core.Theory
open Lean Meta

/-- What can decide which token a statement means. -/
inductive Decides where
  /-- This field of the state of this contract. -/
  | field (spec name : Name)
  | anything
  deriving BEq, Hashable, Repr

/-- The names of the project. -/
structure Known where
  /-- A word of the engine that speaks of a gain. -/
  word : Name → Bool
  mine : Name → Bool
  /-- An import has made it, and it has been compared. -/
  made : Name → Bool
  specs : List Name

/-- What a term depends on: the variables of the statement, and what is read from a history. -/
structure Reads where
  vars : Std.HashSet FVarId := {}
  choices : Std.HashSet Decides := {}
  deriving Inhabited

private structure Walk where
  /-- Bound by a quantifier of the statement: a number, an address, a group, the name of a contract, or a history that is not in `whole`. -/
  plain : Std.HashSet FVarId := {}
  /-- The history that the statement is about, the first one behind a ∀ in front. Nearly every part reads its state, and this doesn't tie it. -/
  whole : Std.HashSet FVarId := {}
  /-- What each part of the statement ties together. -/
  parts : Array Reads := #[]
  tokens : Array (Option Name × Reads) := #[]

private abbrev WalkM := ReaderT Known (StateRefT Walk MetaM)

/-- The statement without the definitions of the user, so that everything stands where it is used. -/
private def unfolded (e : Expr) : WalkM Expr := do
  let known ← read
  let env ← getEnv
  let e ← Core.transform e (pre := fun e => do
    let e := e.headBeta
    match e.getAppFn with
    | .const n us => match if known.mine n && !known.made n then env.find? n else none with
      | some (.defnInfo d) => return .visit ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)
      | _ => return .continue e
    | .letE .. => return .continue e
    | _ => return .continue e)
  Core.betaReduce (← zetaReduce e)

/-- The type of a variable that knows nothing about a history: numbers, addresses, groups, and enumerations such as the names of the contracts of a
common history. In `Fin n` a variable `n` can be tied to the state, so such a type is not one of them. -/
private def plainType (d : Expr) : WalkM Bool := do
  if d.hasFVar then return false
  let env ← getEnv
  return d.getUsedConstants.all fun n =>
    [``Nat,``Spec.Address,``Spec.Group,``List,``Bool,``Int,``Fin,``OfNat.ofNat,``instOfNatNat].contains n || match env.find? n with
      | some (.inductInfo i) => i.ctors.all fun c => (env.find? c).any (·.type.isConst)
      | _ => false

/-- A life, or a history of several contracts. -/
private def isHistory (type : Expr) : MetaM Bool := return [``Spec.Life,``Spec.Together].any (← whnf type).isAppOf

/-- What `e` depends on. In a part of the statement a gain by itself is left out: `h.gain G t ≤ 0` does not decide what `t` is. If something
else stands beside it, as in `t = if h.gain G ether ≤ 0 then a else b`, the gain decides like the state. -/
private partial def reads (part : Bool) (e : Expr) : WalkM Reads := do
  let (_,_,r,gained) ← (go {} e).run ({},{},false)
  return if gained && !r.vars.isEmpty then {r with choices := r.choices.insert .anything} else r
where
  add (d : Decides) : StateT (Std.HashSet Expr × Reads × Bool) WalkM Unit := modify fun (s,r,g) => (s,{r with choices := r.choices.insert d},g)
  var (x : FVarId) : StateT (Std.HashSet Expr × Reads × Bool) WalkM Unit := modify fun (s,r,g) => (s,{r with vars := r.vars.insert x},g)
  /-- A history of which only an address or a state is read. A contract that is named decides nothing. Its name can be computed. -/
  whose (bound : Std.HashSet FVarId) (e : Expr) : StateT (Std.HashSet Expr × Reads × Bool) WalkM Unit := do
    let e := e.consumeMData
    if let .fvar x := e then if (← getThe Walk).whole.contains x then
      -- So a part ties the whole history only if it speaks of it as a value, as in `h = …`.
      return ← if part then pure () else var x
    let args := e.getAppArgs
    match e.getAppFn with
    | .const n _ =>
      if n == ``Spec.Together.life && 2 ≤ args.size then
        whose bound args[args.size-2]!
        go bound args.back!
      else if (← read).made n && args.size == 1 && (← isHistory (← inferType args[0]!)) then whose bound args[0]!
      else go bound e
    | _ => go bound e
  /-- `bound` are the variables inside of `e`. What they are comes from the rest of `e`. -/
  go (bound : Std.HashSet FVarId) (e : Expr) : StateT (Std.HashSet Expr × Reads × Bool) WalkM Unit := do
    if (← get).1.contains e then return
    modify fun (s,r) => (s.insert e,r)
    let known ← read
    let whole := fun (e : Expr) => return e.consumeMData.isFVar && (← getThe Walk).whole.contains e.consumeMData.fvarId!
    match e with
    | .lit _ | .sort _ => return
    | .const n _ => if let some d := field? (← getEnv) known n then add d
    | .fvar x =>
      if (← getThe Walk).plain.contains x then var x
      else unless bound.contains x do
        if ← whole e then var x
        add .anything
    | .mdata _ b => go bound b
    | .proj _ _ b =>
      if ← isHistory (← inferType b) then add .anything
      go bound b
    | .lam x d b _ | .forallE x d b _ =>
      go bound d
      withLocalDeclD x d fun v => go (bound.insert v.fvarId!) (b.instantiate1 v)
    | .letE _ _ v b _ => go bound (b.instantiate1 v)
    | .mvar _ | .bvar _ => add .anything
    | .app .. =>
      -- A proof has no value. What `Classical.choose` takes stands in its other argument too.
      if ← isProof e then return
      let args := e.getAppArgs
      match e.getAppFn with
      | .const n _ =>
        if part && known.word n then return ← modify fun (s,r,_) => (s,r,true)
        if n == ``Spec.Life.me && args.size == 2 then return ← whose bound args[1]!
        -- The whole state at the start, in the hands of another word: it stays what it was, so only whose it is can decide something.
        if n == ``Spec.Life.start && args.size == 3 then return ← whose bound args[2]!
        if n == ``Spec.Together.me && 2 ≤ args.size then
          whose bound args[args.size-2]!
          return ← go bound args.back!
        match field? (← getEnv) known n with
        | some d =>
          let s := args[0]!.consumeMData
          let at_ := fun n => s.isAppOf n && s.getAppNumArgs == 3
          -- The start stays what it was.
          unless at_ ``Spec.Life.start do add d
          if at_ ``Spec.Life.start || at_ ``Spec.Life.now then whose bound s.appArg! else go bound s
          (args.toList.drop 1).forM (go bound)
        | none =>
          if (← isHistory (← inferType e)) && (n == ``Spec.Together.life || known.made n) then return ← whose bound e
          -- What the engine reads of a history, such as its calls, can be anything, and doesn't say which history it is.
          let ours := known.made n || [``Spec.Life,``Spec.Together].any (·.isPrefixOf n)
          for a in args do
            -- Whoever compares two histories that the statement names asks only which ones they are. Everybody else can read all of them.
            -- Another term can be a history of which its type or its definition tells more.
            if ← isHistory (← inferType a) then
              unless [``Eq,``Ne,``HEq,``ite,``dite].contains n && named known a.consumeMData do add .anything
            unless ours && (← whole a) do go bound a
      | f => go bound f; args.forM (go bound)
  /-- A variable, a contract of a common history, or a choice. What stands in a choice is looked at by itself. -/
  named (known : Known) (e : Expr) : Bool := match e, e.getAppFn with
    | .fvar _, _ => true
    | _, .const n _ => [``Spec.Together.life,``ite,``dite].contains n || known.made n
    | _, _ => false
  /-- A field of a state. What takes a whole state apart, as a `match` does, is none: it reads the state that it is given. -/
  field? (env : Environment) (known : Known) (n : Name) : Option Decides := match n with
    | .str (.str x "State") f =>
      if f != "mk" && !(isAuxRecursor env n || env.isConstructor n || (env.find? n matches some (.recInfo _))) && known.made n && known.specs.contains (x ++ `spec) then some (.field (x ++ `spec) n) else none
    | _ => none

/-- Goes through a statement. Its premises and the members of a conjunction are its parts, and each one can tie a variable to the state. Any other
formula is one part as a whole, since `(a → t = u) ∧ (¬ a → t = v)` ties `t` to `a`. If the statement is only a piece of a definition, nobody knows
what its variables stand for, and `outer` is false. `front` is true for what stands behind nothing but ∀, premises and ∧, and `first` until a
history has been bound there. -/
private partial def walk (outer front first : Bool) (e : Expr) : StateT (Std.HashSet Expr) WalkM Unit := do
  let e := e.consumeMData
  if (← get).contains e then return
  modify (·.insert e)
  let bind := fun (front first : Bool) (x : Name) (d b : Expr) => withLocalDeclD x d fun v => do
    let history ← isHistory d
    if outer then
      -- The contract can depend on another variable too, as in `Life (p i)`.
      if history && d.hasFVar then pure ()
      else if history && first then modifyThe Walk fun w => {w with whole := w.whole.insert v.fvarId!}
      else if history || (← plainType d) then modifyThe Walk fun w => {w with plain := w.plain.insert v.fvarId!}
    walk outer front (first && !history) (b.instantiate1 v)
  match e with
  | .forallE x d b _ =>
    unless front do tie e
    if ← isProp d then walk outer false false d
    bind front first x d b
  | .letE _ _ v b _ => walk outer front first (b.instantiate1 v)
  | _ => match e.getAppFnArgs with
    | (``And,#[a,b]) => walk outer front first a; walk outer front first b
    | (``Or,#[a,b]) | (``Iff,#[a,b]) => tie e; walk outer false false a; walk outer false false b
    | (``Not,#[a]) => tie e; walk outer false false a
    | (``Exists,#[_,f]) => match f.consumeMData with
      | .lam x d b _ => bind false false x d b
      | _ => tie e; discard <| (gains e).run {}
    | _ => tie e; discard <| (gains e).run {}
where
  tie (e : Expr) : StateT (Std.HashSet Expr) WalkM Unit := do
    let r ← reads true e
    modifyThe Walk fun w => {w with parts := w.parts.push r}
  /-- The gains in a part. A variable that is bound in here, as in a sum over a list, can stand for anything. -/
  gains (e : Expr) : StateT (Std.HashSet Expr) WalkM Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app .. =>
      let args := e.getAppArgs
      if let .const n _ := e.getAppFn then
        let known ← read
        if known.word n then
          let whose := args[0]?.bind (·.consumeMData.constName?)
          -- The contract can be chosen like the token, also if the token is ether or a field of this contract.
          if [``Spec.Life.gain,``Spec.Life.gainAfter].contains n then if let some life := args[1]? then
            let r ← reads false (mkApp2 (mkConst ``Spec.Life.me) args[0]! life)
            modifyThe Walk fun w => {w with tokens := w.tokens.push (whose,r)}
          for (held,t) in (heldBy (← getEnv) known.mine n args).getD [] do
            if held == .any then
              let r ← reads false t
              modifyThe Walk fun w => {w with tokens := w.tokens.push (whose,r)}
      else gains e.getAppFn
      args.forM gains
    | .lam x d b _ | .forallE x d b _ => gains d; withLocalDeclD x d fun v => gains (b.instantiate1 v)
    | .letE _ _ v b _ => gains (b.instantiate1 v)
    | .mdata _ b | .proj _ _ b => gains b
    | _ => return

/-- What the parts of a statement tell about the variables of a token. -/
private partial def tied (parts : Array Reads) (r : Reads) : Reads :=
  let more := parts.foldl (init := r) fun r x =>
    if x.vars.any r.vars.contains then {vars := x.vars.fold (·.insert ·) r.vars, choices := x.choices.fold (·.insert ·) r.choices} else r
  if more.vars.size == r.vars.size && more.choices.size == r.choices.size then r else tied parts more

/-- What decides the tokens of the gains in this statement, or whose gains they are, if anything does: the contract of each gain, and a field or
anything. A token that is read as a field, ether or another contract is not here, see `Held`. -/
def decided (known : Known) (statement : Expr) : MetaM (List (Option Name × Decides)) := do
  let env ← getEnv
  let go : WalkM Unit := do
    let e ← unfolded statement
    discard <| (walk true true true e).run {}
    -- What cannot be unfolded, such as a structure of the user: there the gain stands in a type of its own.
    let mut seen : Std.HashSet Name := {}
    let mut todo := e.getUsedConstants.toList
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n || !known.mine n || known.made n then continue
      seen := seen.insert n
      let some c := env.find? n | continue
      let more := match c with
        | .inductInfo i => i.ctors.filterMap fun c => (env.find? c).map ConstantInfo.type
        | .thmInfo _ | .axiomInfo _ => [c.type]
        | c => c.type :: (c.value? (allowOpaque := true)).toList
      for x in more do
        let x ← unfolded x
        discard <| (walk false false false x).run {}
        todo := x.getUsedConstants.toList ++ todo
  try
    let (_,w) ← (go.run known).run {}
    return (w.tokens.toList.flatMap fun (spec,r) => (tied w.parts r).choices.toList.map (spec,·)).eraseDups
  catch _ => return [(none,.anything)]

end Hence.Core.Theory
