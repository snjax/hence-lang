import Hence.Core.Theory.Uncounted

/-! A gain looks at one token in the whole history. If the state decides which token a statement means, the statement says nothing about the
tokens that it would have meant before. So the report asks here what can decide it. The answer is never "this form is not known": where the
reading does not get to the end, anything can. -/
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
  /-- Bound by a quantifier of the statement, and of a type whose values say nothing about a history. -/
  plain : Std.HashSet FVarId := {}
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

/-- The type of a variable that knows nothing about a history: numbers, addresses, groups, and the names of the contracts of a common history. -/
private def plainType (d : Expr) : WalkM Bool := do
  let env ← getEnv
  let known ← read
  return d.getUsedConstants.all fun n =>
    [``Nat,``Spec.Address,``Spec.Group,``List,``Bool,``Int,``Fin,``OfNat.ofNat,``instOfNatNat].contains n ||
      known.made n && match env.find? n with
        | some (.inductInfo i) => i.ctors.all fun c => (env.find? c).any (·.type.isConst)
        | _ => false

/-- The life of one contract, named and not computed. -/
private partial def oneLife (known : Known) (e : Expr) : Bool := match e.consumeMData with
  | .fvar _ => true
  | .const n _ => known.made n
  | e => match e.getAppFn with
    | .const n _ => (known.made n || n == ``Spec.Together.life) && (e.getAppArgs.back?).any fun x => oneLife known x || x.isConst
    | _ => false

/-- What `e` depends on. In a part of the statement a gain itself is left out: `h.gain G t ≤ 0` does not decide what `t` is. -/
private partial def reads (part : Bool) (e : Expr) : WalkM Reads := return (← (go {} e).run ({},{})).2.2
where
  add (d : Decides) : StateT (Std.HashSet Expr × Reads) WalkM Unit := modify fun (s,r) => (s,{r with choices := r.choices.insert d})
  /-- `bound` are the variables inside of `e`. What they are comes from the rest of `e`. -/
  go (bound : Std.HashSet FVarId) (e : Expr) : StateT (Std.HashSet Expr × Reads) WalkM Unit := do
    if (← get).1.contains e then return
    modify fun (s,r) => (s.insert e,r)
    let known ← read
    let life := fun (n : Name) => [``Spec.Life.me,``Spec.Life.start].contains n
    match e with
    | .lit _ | .sort _ => return
    | .const n _ => if let some d := field? known n then add d
    | .fvar x =>
      if (← getThe Walk).plain.contains x then modify fun (s,r) => (s,{r with vars := r.vars.insert x})
      else unless bound.contains x do add .anything
    | .mdata _ b | .proj _ _ b => go bound b
    | .lam x d b _ | .forallE x d b _ =>
      go bound d
      withLocalDeclD x d fun v => go (bound.insert v.fvarId!) (b.instantiate1 v)
    | .letE _ _ v b _ => go bound (b.instantiate1 v)
    | .mvar _ | .bvar _ => add .anything
    | .app .. =>
      if ← isProof e then return
      let args := e.getAppArgs
      match e.getAppFn with
      | .const n _ =>
        if part && known.word n then return
        if life n && (args.back?).any (oneLife known) then return
        if n == ``Spec.Together.me && 2 ≤ args.size && oneLife known args[args.size-2]! then return ← go bound args.back!
        match field? known n with
        | some d =>
          let s := args[0]!.consumeMData
          let at_ := fun n => s.isAppOf n && (s.getAppArgs.back?).any (oneLife known)
          -- The start stays what it was.
          unless at_ ``Spec.Life.start do
            add d
            unless at_ ``Spec.Life.now || s.isFVar do go bound s
          (args.toList.drop 1).forM (go bound)
        | none => args.forM (go bound)
      | f => go bound f; args.forM (go bound)
  field? (known : Known) (n : Name) : Option Decides := match n with
    | .str (.str x "State") f =>
      if f != "mk" && known.made n && known.specs.contains (x ++ `spec) then some (.field (x ++ `spec) n) else none
    | _ => none

/-- Goes through a statement. Behind its quantifiers and connectives stand the parts, and each one can tie a variable to the state. If the
statement is only a piece of a definition, nobody knows what its variables stand for, and `outer` is false. -/
private partial def walk (outer : Bool) (e : Expr) : StateT (Std.HashSet Expr) WalkM Unit := do
  let e := e.consumeMData
  if (← get).contains e then return
  modify (·.insert e)
  let bind := fun (x : Name) (d b : Expr) => withLocalDeclD x d fun v => do
    if outer && (← plainType d) then modifyThe Walk fun w => {w with plain := w.plain.insert v.fvarId!}
    walk outer (b.instantiate1 v)
  match e with
  | .forallE x d b _ => if ← isProp d then walk outer d
                        bind x d b
  | .letE _ _ v b _ => walk outer (b.instantiate1 v)
  | _ => match e.getAppFnArgs with
    | (``And,#[a,b]) | (``Or,#[a,b]) | (``Iff,#[a,b]) => walk outer a; walk outer b
    | (``Not,#[a]) => walk outer a
    | (``Exists,#[_,f]) => match f.consumeMData with
      | .lam x d b _ => bind x d b
      | _ => part e
    | _ => part e
where
  part (e : Expr) : StateT (Std.HashSet Expr) WalkM Unit := do
    let r ← reads true e
    modifyThe Walk fun w => {w with parts := w.parts.push r}
    discard <| (gains e).run {}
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
          for (held,t) in (heldBy (← getEnv) known.mine n args).getD [] do
            if held == .any then
              let r ← reads false t
              modifyThe Walk fun w => {w with tokens := w.tokens.push (args[0]?.bind (·.consumeMData.constName?),r)}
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

/-- What decides the tokens of the gains in this statement, if anything does: the contract of each gain, and a field or anything. A gain
whose token is read as a field, ether or another contract is not here, see `Held`. -/
def decided (known : Known) (statement : Expr) : MetaM (List (Option Name × Decides)) := do
  let env ← getEnv
  let go : WalkM Unit := do
    let e ← unfolded statement
    discard <| (walk true e).run {}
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
        discard <| (walk false x).run {}
        todo := x.getUsedConstants.toList ++ todo
  try
    let (_,w) ← (go.run known).run {}
    return (w.tokens.toList.flatMap fun (spec,r) => (tied w.parts r).choices.toList.map (spec,·)).eraseDups
  catch _ => return [(none,.anything)]

end Hence.Core.Theory
