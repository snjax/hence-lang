import Lean

/-!
Steps of the prover look for an expression by the name of a constant and the number of its arguments: `e.isAppOfArity ``Request.call 5`,
`(``Prod.mk,#[_,_,a,b])`, `let_expr And a b := e`. If a constructor gets one more field, such a step finds nothing any more. There is no error, only
some proofs fail that went through before. So `#check_arities` reads all compiled definitions of the engine and compares each such number with the
constant that it belongs to. It stands in Hence.lean, behind everything else, and a wrong number stops the build and names the definition.

The numbers stand in the code on purpose and are not taken from the constructor: whoever adds a field has to look at the places, since the others
may have got a new position. A test by `isAppOf` alone has no number, so nobody notices it here. Where a step takes an argument by its position, it
should use `isAppOfArity`.
-/
namespace Hence.Core.Arity
open Lean Meta

/-- A definition that names a constant together with a number of arguments. -/
structure Place where
  decl : Name
  const : Name
  args : Nat
  /-- An expression is built, and only the explicit arguments are given. -/
  builds : Bool := false
  deriving BEq, Hashable

private def string? : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- A name that stands in the code, quoted or in a pattern. -/
partial def nameOf? (e : Expr) : Option Name :=
  let e := e.consumeMData
  let xs := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Name.anonymous => some .anonymous
  | some ``Name.str => do return .str (← nameOf? (← xs[0]?)) (← string? (← xs[1]?))
  | some ``Name.mkStr => do return .str (← nameOf? (← xs[0]?)) (← string? (← xs[1]?))
  | some (.str (.str (.str .anonymous "Lean") "Name") m) =>
    if m == "mkSimple" || "mkStr".isPrefixOf m then xs.foldlM (fun n s => return .str n (← string? s)) .anonymous else none
  | _ => none

/-- The number of elements of a list or an array whose elements stand in the code. -/
partial def sizeOf? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  let xs := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``List.nil => some 0
  | some ``List.cons => do return (← sizeOf? (← xs[2]?)) + 1
  | some ``List.toArray => do sizeOf? (← xs[1]?)
  | some ``Array.mk => do sizeOf? (← xs[1]?)
  | some ``Array.empty => some 0
  | some ``Array.push => do return (← sizeOf? (← xs[1]?)) + 1
  | some (.str (.str .anonymous "Array") m) => if "mkArray".isPrefixOf m then some (xs.size - 1) else none
  | _ => none

/-- The constant that a pattern or a builder names: `.const ``C us`. -/
private def constOf? (e : Expr) : Option Name :=
  let e := e.consumeMData
  if e.isAppOfArity ``Expr.const 2 || e.isAppOfArity ``mkConst 2 then nameOf? (e.getArg! 0) else none

/-- A pattern `x@p` is `p`. -/
private partial def bare (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``namedPattern 4 then bare (e.getArg! 2) else e

/-- `.app (.app (.const ``C us) a) b`, written out. -/
private partial def spine? (e : Expr) (n : Nat := 0) : Option (Name × Nat) :=
  let e := bare e
  if e.isAppOfArity ``Expr.app 2 || e.isAppOfArity ``mkApp 2 then spine? (e.getArg! 0) (n+1) else (·,n) <$> constOf? e

/-- A pattern as a row of names and numbers of arguments. A number belongs to the name in front of it. -/
private partial def row (e : Expr) (out : Array (Name ⊕ Nat)) : Array (Name ⊕ Nat) := Id.run do
  let e := bare e
  if let some n := nameOf? e then return out.push (.inl n)
  if let some k := sizeOf? e then
    let mut out := out.push (.inr k)
    -- The arguments can be patterns too.
    let mut rest := if e.isAppOf ``List.toArray || e.isAppOf ``Array.mk then e.appArg! else e
    while rest.isAppOfArity ``List.cons 3 do
      out := row (rest.getArg! 1) out
      rest := rest.getArg! 2
    return out
  let mut out := out
  if let some (c,n) := spine? e then
    out := (out.push (.inl c)).push (.inr n)
    let mut e := e
    for _ in [0:n] do
      out := row e.appArg! out
      e := bare e.appFn!.appArg!
    return out
  for x in e.getAppArgs do out := row x out
  return out

/-- What a matcher compares: each alternative has a type that ends with its patterns. -/
private def matched (type : Expr) : Array (Name × Nat) := Id.run do
  let mut out := #[]
  let mut type := type
  while type.isForall do
    let r := row type.bindingDomain!.getForallBody #[]
    for i in [1:r.size] do
      if let (some (.inl c),some (.inr n)) := (r[i-1]?,r[i]?) then out := out.push (c,n)
    type := type.bindingBody!
  return out

/-- `e.isConstOf ``C` is the constant without arguments. `let_expr C a b := e` takes one argument after the other off `e` and then asks for the
name. `heads` says for each bound variable how many are off. -/
private partial def taken (heads : List (Option Nat)) (e : Expr) (out : Array (Name × Nat)) : Array (Name × Nat) :=
  let off (x : Expr) : Option Nat := match x.consumeMData with
    | .bvar i => (heads[i]?).join
    | _ => none
  match e with
  | .lam _ t b _ | .forallE _ t b _ => taken (none :: heads) b (taken heads t out)
  | .letE _ t v b _ =>
    let v' := v.consumeMData
    let here := if v'.isAppOf ``Expr.cleanupAnnotations then some 0 else if v'.isAppOfArity ``Expr.appFnCleanup 2 then (· + 1) <$> off (v'.getArg! 0) else none
    taken (here :: heads) b (taken heads v (taken heads t out))
  | .mdata _ b | .proj _ _ b => taken heads b out
  | .app f a =>
    let out := if e.isAppOfArity ``Expr.isConstOf 2 then
      match nameOf? (e.getArg! 1), off (e.getArg! 0) with
      | some c, some n => out.push (c,n)
      -- the head of a term has its arguments behind it, everything else is the constant alone
      | some c, none => if (e.getArg! 0).consumeMData.isAppOf ``Expr.getAppFn then out else out.push (c,0)
      | none, _ => out
      else out
    taken heads a (taken heads f out)
  | _ => out

/-- The functions that are given a constant and its arguments. -/
private def counting : List Name := [``Expr.isAppOfArity,``Expr.isAppOfArity',``Expr.app1?,``Expr.app2?,``Expr.app3?,``Expr.app4?,``mkAppM,``mkAppN,
  ``and,``mkAppOptM,``mkAppB,``mkApp2,``mkApp3,``mkApp4,``mkApp5,``mkApp6,``mkApp7,``mkApp8]

private def counted (e : Expr) : Option (Name × Nat × Bool) :=
  let xs := e.getAppArgs
  let all (n : Nat) : Option (Name × Nat × Bool) := do return (← constOf? (← xs[0]?),n,true)
  match e.getAppFn.constName? with
  | some ``Expr.isAppOfArity | some ``Expr.isAppOfArity' => do return (← nameOf? (← xs[1]?),← (← xs[2]?).nat?,false)
  | some ``Expr.app1? => do return (← nameOf? (← xs[1]?),1,false)
  | some ``Expr.app2? => do return (← nameOf? (← xs[1]?),2,false)
  | some ``Expr.app3? => do return (← nameOf? (← xs[1]?),3,false)
  | some ``Expr.app4? => do return (← nameOf? (← xs[1]?),4,false)
  | some ``and =>
    -- `n == ``C && args.size == 4`
    let same {α : Type} (e : Expr) (side : Expr → Option α) : Option α := if e.isAppOfArity ``BEq.beq 4 then side (e.getArg! 3) else none
    let size (e : Expr) : Option Nat := do
      guard ((← e.getAppArgs[2]?).isAppOf ``Array.size || (← e.getAppArgs[2]?).isAppOf ``Expr.getAppNumArgs)
      same e (·.nat?)
    -- The conditions of a row are nested to the left.
    let last (e : Expr) : Option Expr := if e.isAppOfArity ``and 2 then some (e.getArg! 1) else some e
    do return (← same (← last (← xs[0]?)) nameOf?,← size (← xs[1]?),false)
  | some ``mkAppOptM => do return (← nameOf? (← xs[0]?),← sizeOf? (← xs[1]?),true)
  | some ``mkAppM => do return (← nameOf? (← xs[0]?),← sizeOf? (← xs[1]?),true)
  | some ``mkAppN => do return (← constOf? (← xs[0]?),← sizeOf? (← xs[1]?),true)
  | some ``mkAppB | some ``mkApp2 => all 2
  | some ``mkApp3 => all 3 | some ``mkApp4 => all 4 | some ``mkApp5 => all 5
  | some ``mkApp6 => all 6 | some ``mkApp7 => all 7 | some ``mkApp8 => all 8
  | _ => none

/-- The places in one definition. -/
def places (decl : Name) (info : ConstantInfo) (value : Expr) : CoreM (Array Place) := do
  if isMatcherCore (← getEnv) decl then return (matched info.type).map fun (c,n) => ⟨decl,c,n,false⟩
  let used := value.getUsedConstants
  let mut out := #[]
  if used.contains ``Expr.isConstOf then out := (taken [] value #[]).map fun (c,n) => ⟨decl,c,n,false⟩
  if used.any counting.contains then
    let found ← IO.mkRef #[]
    value.forEach fun e => do
      if e.isApp then if let some (c,n,b) := counted e then found.modify (·.push ⟨decl,c,n,b⟩)
    out := out ++ (← found.get)
  return out

/-- How many arguments a constant has by its type, how many of them are explicit, and how many it takes if definitions in the type are unfolded: a
state is a function, so `s.update t ks v` has four. -/
def arity (info : ConstantInfo) : MetaM (Nat × Nat × Nat) := do
  let rec go (e : Expr) (n k : Nat) : Nat × Nat := match e with
    | .forallE _ _ b i => go b (n+1) (if i.isExplicit then k+1 else k)
    | .mdata _ e => go e n k
    | _ => (n,k)
  let (n,k) := go info.type 0 0
  return (n,k,← forallTelescopeReducing info.type fun xs _ => return xs.size)

/-- Places that name a constant with fewer arguments than it has, and mean it: a predicate without the value that it speaks about, the front
of an update, a state without table and keys. An entry has both numbers, so it fits only as long as the constant doesn't change. -/
def partly : List (Name × Nat × Nat) := [
  (`Hence.Core.Math.IsMax,1,2), (`Hence.Core.Math.IsMin,1,2), (`Hence.Core.Math.Convex.Below,1,2),
  (`Hence.Core.Math.shrink,4,5), (`Hence.Core.Exec.Fills,3,4), (`Hence.Core.Spec.Update.mk,2,3), (`Hence.Core.Exec.Val.state,2,4)]

/-- What is wrong with a place. -/
def Place.fault? (p : Place) : MetaM (Option MessageData) := do
  let some info := (← getEnv).find? p.const | return none
  let (n,k,most) ← arity info
  if p.builds then
    -- A theorem or a function can be given a part of its arguments, a constructor always gets all.
    if info.isCtor && p.args != k && p.args != n then return some (m!"builds `{.ofConstName p.const}` from {p.args} arguments, and it has {k}")
    return none
  -- A constant that is no constructor is often looked for alone, at the head of a term.
  if p.args == 0 && !info.isCtor then return none
  if p.args == n || (n < p.args && p.args ≤ most && !info.isCtor) || partly.contains (p.const,p.args,n) then return none
  return m!"looks for `{.ofConstName p.const}` with {p.args} arguments, and it has {n}"

/-- The definition that somebody has written, without the parts that Lean has made of it. -/
private partial def written (c : Name) : CoreM (Name × Option DeclarationRanges) := do
  if let some r ← findDeclarationRanges? c then return (c,some r)
  match c with
  | .str p _ | .num p _ => if p.isAnonymous then return (c,none) else written p
  | .anonymous => return (c,none)

/-- All places in the definitions that `mine` chooses. -/
def all (mine : Name → Bool) : CoreM (Array Place) := do
  let env ← getEnv
  let mut out : Array Place := #[]
  for (c,info) in env.constants.toList do
    -- no step stands in a proof
    if info matches .thmInfo _ || !mine c then continue
    let some v := info.value? (allowOpaque := true) | continue
    for p in ← places c info v do unless out.back? == some p do out := out.push p
  return out

/-- The faults of these places, each with where it stands. -/
def faults (ps : Array Place) : MetaM (Array MessageData) := do
  let env ← getEnv
  let mut told : Std.HashSet (Name × Name × Nat) := {}
  let mut out := #[]
  for p in ps do
    let some fault ← p.fault? | continue
    let (c,range) ← written p.decl
    if told.contains (c,p.const,p.args) then continue
    told := told.insert (c,p.const,p.args)
    let file := match env.getModuleIdxFor? p.decl with
      | some i => m!"{(env.header.moduleNames[i.toNat]!).toString.replace "." "/"}.lean"
      | none => m!"this file"
    out := out.push m!"{file}{match range with | some r => m!", line {r.range.pos.line}" | none => m!""}: {privateToUserName c} {fault}"
  return out

/-- Stops the build if a definition of the engine names a constant with a number of arguments that it doesn't have. -/
elab "#check_arities" : command => Elab.Command.liftTermElabM do
  let env ← getEnv
  let ps ← all fun c => (env.getModuleIdxFor? c).any fun i => (`Hence).isPrefixOf env.header.moduleNames[i.toNat]!
  let wrong ← faults ps
  unless wrong.isEmpty do
    throwError "These steps count arguments, and the constant has another number of them now. They would find nothing any more, without an error.\n{MessageData.joinSep wrong.toList "\n"}"

end Hence.Core.Arity
