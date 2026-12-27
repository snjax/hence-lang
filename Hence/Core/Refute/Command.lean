import Hence.Core.Refute.Search
import Hence.Core.Refute.Solve
import Hence.Core.Refute.Tell
import Hence.Core.Theory.Words
import Hence.Core.Refute.Quote

/-!
`refute name : ∀ h : Life p, …` looks for a history that breaks the statement and proves `¬ …` from it. The measure of
the search comes from the statement: `a ≤ b` is broken by `a - b`, so the search can climb to a counterexample.
If it finds nothing it says so, and adds no theorem.
-/
namespace Hence.Core.Refute
open Lean Meta Elab Spec

/- ## How far a statement is broken -/

/-- Values that are tried for a number or a group that a statement speaks about, besides the history. -/
class Tried (α : Type) where
  tries : Cast → List α

instance : Tried Nat := ⟨fun t => t.moments ++ t.people.filter (t.calls < ·)⟩
/-- Single people first, then two that act together, and then everybody: a contract can have enough for any two of its users and not for all. -/
instance : Tried (List Nat) := ⟨fun t =>
  let ps := t.people
  ps.map ([·]) ++ ps.zipIdx.flatMap (fun (a,i) => (ps.drop (i+1)).map ([a,·])) ++ if 2 < ps.length then [ps] else []⟩

/-- `b` counts only where the premise holds. Otherwise it is better to be nearer to the premise, and the more premises hold one
after the other, the better: whoever breaks a later one is only half as far below `ruledOut`. -/
def premise (a : Int) (b : Unit → Int) : Int :=
  if 0 < a then ruledOut - (2^301 + 2^10 * min a (2^290)) else
  let v := b ()
  if v ≤ ruledOut then ruledOut - (ruledOut - v) / 2 else v

/-- `a - b` where `a ≤ b` is broken. Otherwise how near it is, as a part of `a`, so that small and large amounts compare.
`0 ≤ b` holds for things that do not exist, such as a loan that nobody took. It must not hide one that is nearly broken. -/
def gap (a b : Nat) : Int :=
  if b < a then a - b
  else if a = 0 then -2^290
  else max (-2^290) (-(((b - a) * 10^30 + (a - 1)) / a : Nat))

def gapLess (a b : Nat) : Int := if b ≤ a then a - b + 1 else gap a b - 1

/-- What the group has paid and received in these calls, all added up. -/
def turnover (G : Group) (token : Nat) (cs : List Call) : Nat := (cs.map fun c => (c.gain G token).natAbs).sum
/-- The same for a whole life, with what the creator has paid in. -/
def lifeTurnover {p : Core.Spec} (h : Life p) (G : Group) (token : Nat) : Nat :=
  turnover (h.outside G) token h.calls + (paidIn (h.outside G) token h.creator).natAbs
def togetherTurnover {ι : Type} {p : ι → Core.Spec} [DecidableEq ι] [Family p] (h : Together p) (G : Group) (token : Nat) : Nat :=
  turnover (h.outside G) token (h.calls.map (·.2)) + ((Family.members p).map fun i => (paidIn (h.outside G) token (h.life i).creator).natAbs).sum

/-- `a - b` for a gain `a`. Who does nothing neither wins nor loses, and that is far from a gain. Who has paid and got back
exactly as much is near, and nearer than who has lost one part in a million: often only a rounding is missing. -/
def gapGain (moved : Nat) (a b : Int) : Int := if a ≤ b && moved = 0 then -2^290 else a - b

def far (a b : Int) : Int := if a ≤ b then b - a else a - b

/-- The largest value, and where it stands. -/
def most {α : Type} (xs : List α) (f : α → Int) : Option (Int × α) := xs.foldl (fun best x =>
  let v := f x
  match best with | some (u,_) => if u < v then some (v,x) else best | none => some (v,x)) none

def over {α : Type} (xs : List α) (f : α → Int) : Int := ((most xs f).map (·.1)).getD (-2^600)

/-- How far a statement about each member of a list is broken. -/
def each {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map fun x => max 0 (f x)).sum

/-- All premises hold and the statement behind them is broken. -/
def alsoIn (a : List Int) (b : List (List Int)) : List (List Int) := b.map (· ++ a)
/-- Both parts are broken. -/
def bothOf (a b : List (List Int)) : List (List Int) := a.flatMap fun x => b.map (x ++ ·)

/-- For `xs = []`: how long the list is. That tells more than yes or no. -/
def lengths? (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if b.isAppOf ``List.nil then return some (← mkAppM ``List.length #[a])
  if a.isAppOf ``List.nil then return some (← mkAppM ``List.length #[b])
  return none

/-- The values that are tried for the variable `n` of the type `t`. A second history has none, since a search follows one. -/
def tries (n : Name) (t story : Lean.Expr) : MetaM Lean.Expr := do
  try mkAppOptM ``Tried.tries #[t,none,story] catch _ =>
    let n := n.eraseMacroScopes
    if [``Life,``Together].contains ((← whnfR t).getAppFn.constName?.getD .anonymous) then
      throwError "the search looks at one contract or at one common history only, and {n} is another history. With hence_together the contracts stand in one common history"
    throwError "the search has no values to try for {n}, which is of the type {t}"

/-- A term for how far the statement is broken: positive exactly if it is false. `story` is the story of the life.
With `met` only the premises count, and it is positive exactly if all of them hold. -/
partial def broken (story : Lean.Expr) (e : Lean.Expr) (met : Bool := false) : MetaM Lean.Expr := do
  let int (x : Lean.Expr) : MetaM Lean.Expr := do
    if (← whnfR (← inferType x)).isConstOf ``Nat then mkAppM ``Int.ofNat #[x] else return x
  let natural (x : Lean.Expr) : MetaM Bool := return (← whnfR (← inferType x)).isConstOf ``Nat
  let number (x : Lean.Expr) : MetaM Bool := do
    let t ← whnfR (← inferType x); return t.isConstOf ``Nat || t.isConstOf ``Int
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ e => broken story e met
  | .letE _ _ v b _ => broken story (b.instantiate1 v) met
  | .forallE n t b bi =>
    if ← isProp t then
      if b.hasLooseBVars then throwError "the premise {t} is used in the statement behind it"
      -- `p → False` says that `p` never happens, as `¬ p` does. This is the claim and no premise.
      if met && b.isConstOf ``False then return ← broken story (mkNot t) met
      let rest ← broken story b met
      return ← mkAppM ``premise #[← broken story t,.lam `u (.const ``Unit []) rest .default]
    if let .forallE _ mem rest _ := b then
      if let (some ``Membership.mem, #[_,c,_,xs,.bvar 0]) := (mem.getAppFn.constName?,mem.getAppArgs) then
        if (← whnfR c).isAppOf ``List && !xs.hasLooseBVars && !rest.hasLooseBVar 0 then
          return ← withLocalDecl n bi t fun x => do
            -- Premises about the members are met if they hold for one of them.
            mkAppM (if met then ``over else ``each) #[xs,← mkLambdaFVars #[x] (← broken story ((rest.lowerLooseBVars 1 1).instantiate1 x) met)]
    withLocalDecl n bi t fun x => do
      let f ← mkLambdaFVars #[x] (← broken story (b.instantiate1 x) met)
      mkAppM ``over #[← tries n t story,f]
  | _ =>
  if met then
    -- Behind the last premise. The name of a statement can still hide some.
    if let some e' ← delta? e then if (← whnfCore e').isForall then return ← broken story e' met
    return toExpr (1 : Int)
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``And, #[a,b] => mkAppM ``max #[← broken story a,← broken story b]
  | some ``Or, #[a,b] => mkAppM ``min #[← broken story a,← broken story b]
  | some ``LE.le, #[_,_,a,b] | some ``GE.ge, #[_,_,b,a] =>
    if ← natural a then mkAppM ``gap #[a,b]
    else if let some m ← moved? a then mkAppM ``gapGain #[m,a,b]
    else if ← number a then mkAppM ``HSub.hSub #[a,b] else decided e
  | some ``LT.lt, #[_,_,a,b] | some ``GT.gt, #[_,_,b,a] =>
    if ← natural a then mkAppM ``gapLess #[a,b]
    else if ← number a then mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[a,b],toExpr (1 : Int)] else decided e
  | some ``Eq, #[_,a,b] =>
    if ← number a then return ← mkAppM ``far #[← int a,← int b]
    match ← lengths? a b with
    | some n => mkAppM ``Int.ofNat #[n]
    | none => decided e
  | _, _ =>
    -- The name of a statement stands for its text.
    if let some e' ← delta? e then broken story e' else decided e
where
  moved? (a : Lean.Expr) : MetaM (Option Lean.Expr) := do
    match a.getAppFn.constName?, a.getAppArgs.toList.reverse with
    | some ``Together.gain, token :: g :: h :: _ =>
      return some (← mkAppM ``togetherTurnover #[h,g,token])
    | some ``Life.gain, token :: g :: h :: _ =>
      return some (← mkAppM ``lifeTurnover #[h,g,token])
    | some ``Life.gainAfter, token :: g :: n :: h :: _ =>
      return some (← mkAppM ``turnover #[← mkAppM ``Life.outside #[h,g],token,← mkAppM ``List.drop #[n,← mkAppM ``Life.calls #[h]]])
    | _, _ => return none
  delta? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some c := e.getAppFn.constName? | return none
    if [``Not,``Iff,``Exists,``Ne,``List.Mem,``Membership.mem].contains c then return none
    let some e' ← Meta.unfoldDefinition? e | return none
    return some e'
  decided (e : Lean.Expr) : MetaM Lean.Expr := do
    let inst ← try synthInstance (← mkAppM ``Decidable #[e]) catch _ =>
      throwError "this part of the statement cannot be evaluated on numbers: {e}"
    return mkApp5 (.const ``ite [1]) (.const ``Int []) e inst (toExpr (0 : Int)) (toExpr (1 : Int))

/-- Numbers that are all positive where the premise holds, without a kink where that is possible. -/
partial def holds (story e : Lean.Expr) : MetaM Lean.Expr := do
  let int (x : Lean.Expr) : MetaM Lean.Expr := do
    if (← whnfR (← inferType x)).isConstOf ``Nat then mkAppM ``Int.ofNat #[x] else return x
  let number (x : Lean.Expr) : MetaM Bool := do
    let t ← whnfR (← inferType x); return t.isConstOf ``Nat || t.isConstOf ``Int
  let list (xs : List Lean.Expr) := mkListLit (.const ``Int []) xs
  let less (a b : Lean.Expr) (k : Int) : MetaM Lean.Expr := do mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[← int b,← int a],toExpr k]
  let e := (← instantiateMVars e).headBeta.consumeMData
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``And, #[a,b] => return ← mkAppM ``List.append #[← holds story a,← holds story b]
  | some ``LE.le, #[_,_,a,b] | some ``GE.ge, #[_,_,b,a] => if ← number a then return ← list [← less a b 1]
  | some ``LT.lt, #[_,_,a,b] | some ``GT.gt, #[_,_,b,a] => if ← number a then return ← list [← less a b 0]
  | some ``Eq, #[_,a,b] => if ← number a then return ← list [← less a b 1,← less b a 1]
  | _, _ => pure ()
  list [← mkAppM ``HSub.hSub #[toExpr (1 : Int),← broken story e]]

/-- The ways in which the statement can be broken, each as numbers that have to be positive then. -/
partial def ways (story e : Lean.Expr) : MetaM Lean.Expr := do
  let int (x : Lean.Expr) : MetaM Lean.Expr := do
    if (← whnfR (← inferType x)).isConstOf ``Nat then mkAppM ``Int.ofNat #[x] else return x
  let number (x : Lean.Expr) : MetaM Bool := do
    let t ← whnfR (← inferType x); return t.isConstOf ``Nat || t.isConstOf ``Int
  let ints := mkApp (.const ``List [0]) (.const ``Int [])
  let one (x : Lean.Expr) : MetaM Lean.Expr := do mkListLit ints [← mkListLit (.const ``Int []) [x]]
  let above (a b : Lean.Expr) (k : Int) : MetaM Lean.Expr := do mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[← int a,← int b],toExpr k]
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ e => ways story e
  | .letE _ _ v b _ => ways story (b.instantiate1 v)
  | .forallE n t b bi =>
    if ← isProp t then
      if b.hasLooseBVars then throwError "the premise {t} is used in the statement behind it"
      return ← mkAppM ``alsoIn #[← holds story t,← ways story b]
    if let .forallE _ mem rest _ := b then
      if let (some ``Membership.mem, #[_,c,_,xs,.bvar 0]) := (mem.getAppFn.constName?,mem.getAppArgs) then
        if (← whnfR c).isAppOf ``List && !xs.hasLooseBVars && !rest.hasLooseBVar 0 then
          return ← withLocalDecl n bi t fun x => do
            mkAppM ``List.flatMap #[← mkLambdaFVars #[x] (← ways story ((rest.lowerLooseBVars 1 1).instantiate1 x)),xs]
    withLocalDecl n bi t fun x => do
      let f ← mkLambdaFVars #[x] (← ways story (b.instantiate1 x))
      mkAppM ``List.flatMap #[f,← tries n t story]
  | _ =>
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``And, #[a,b] => return ← mkAppM ``List.append #[← ways story a,← ways story b]
    | some ``Or, #[a,b] => return ← mkAppM ``bothOf #[← ways story a,← ways story b]
    | some ``LE.le, #[_,_,a,b] | some ``GE.ge, #[_,_,b,a] => if ← number a then return ← one (← above a b 0)
    | some ``LT.lt, #[_,_,a,b] | some ``GT.gt, #[_,_,b,a] => if ← number a then return ← one (← above a b 1)
    | some ``Eq, #[_,a,b] => if ← number a then return ← mkAppM ``List.append #[← one (← above a b 0),← one (← above b a 0)]
    | _, _ => pure ()
    match ← unfold? e with
    | some e' => ways story e'
    | none => one (← broken story e)
where
  unfold? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some c := e.getAppFn.constName? | return none
    if [``Not,``Iff,``Exists,``Ne,``List.Mem,``Membership.mem,``LE.le,``LT.lt,``GE.ge,``GT.gt,``Eq].contains c then return none
    Meta.unfoldDefinition? e

/- ## Beginnings -/

/-- The addresses of people and of tokens in a search. -/
def people : Array Nat := #[1,2,3]
def tokens : Array Nat := #[100,101,102,103]
def place : Nat := 10

/-- Everybody has enough of everything. -/
def purses : Purse := ((#[0] ++ tokens).flatMap fun a => people.map fun x => ((a,x),10^30)).toList

/-- What an address in a constructor is for. -/
inductive Role where
  /-- Somebody who sends transactions. -/
  | person
  | other
  /-- A contract that the new one lets make tokens. Nobody has any of them at the start. -/
  | made
  deriving BEq, Repr

/-- The roles follow from the fields in which the constructor puts the addresses, and from what is called there. If it
does not run with such addresses, they are unknown. -/
def roles (p : Core.Spec) (slots : List Slot) (numbers : Rand (Array Nat)) : Rand (Option (Array Role)) := do
  let calls := p.called.map fun (t,sig) => (t,sig.name)
  for _ in [0:60] do
    let mut args ← numbers
    for (s,i) in slots.zipIdx do if s.ty == .address then args := args.set! i (1000+i)
    if let .ok g := ({purse := purses} : World).create p 1 place 0 args.toList then
      let some h := g.world.host place | return none
      return some <| (slots.zipIdx.map fun (s,i) =>
        let into := h.store.filterMap fun ((t,_),v) => if v = 1000+i then some t else none
        if s.ty != .address || into.isEmpty then .other
        else if calls.any fun (t,m) => into.contains t && m == "mint" then .made
        else if calls.any fun (t,_) => into.contains t then .other else .person).toArray
  return none

/-- Constructors that succeed, with addresses of tokens in their order and numbers of the source, and some of those that failed. -/
def foundings (p : Core.Spec) (count : Nat) : Rand (Array Course × Array Founder) := do
  let known := (constants p).toArray
  let slots := flat p.creation.inputs
  let dated := usesTime p
  let numbers : Rand (Array Nat) := do
    let mut out := #[]
    -- Without a fee, a limit or an amount from the start.
    let zeros ← among #[0,0,50] 0
    let dated := dated && (← chance 33)
    for s in slots do
      if ← chance zeros then out := out.push 0; continue
      -- A deadline that is still to come.
      if dated && (s.ty matches .uint | .word _) && s.ty.bound.all (· > 2^31) && (← chance 40) then
        out := out.push (({} : World).time + (← among (#[1,3600,86400,31536000] ++ known.filter (· < 10^9)) 1))
        continue
      match ← number {arena := {starts := #[], callers := #[], score := fun _ => 0}, ways := #[], known := known, addresses := #[], asked := 0} (#[],#[]) with
      | .lit n => out := out.push (match s.ty.bound with | some b => n % max b 1 | none => n)
      -- A deadline that is still to come.
      | .part .time _ _ more _ => out := out.push (({} : World).time + more)
      | _ => out := out.push 1
    return out
  let roles ← roles p slots numbers
  let mut out := #[]
  let mut lost := #[]
  let mut seen : List (List Nat) := []
  let mut last : Option Founder := none
  for tries in [0:count*600] do
    -- Without any beginning there is no search, so for the first one it tries longer.
    if out.size ≥ count || (tries ≥ count*60 && !out.isEmpty) then break
    let creator ← among people 1
    let mut args ← numbers
    let mut purse := purses
    let mut k := 0
    let places := (slots.zipIdx.filter (·.1.ty == .address)).toArray.map (·.2)
    let own ← if out.size % 6 = 5 then pure places[← below places.size]? else pure none
    for (s,i) in slots.zipIdx do
      if s.ty == .address then
        let role := (roles.bind (·[i]?)).getD .other
        let token := 100+k
        -- Its own address is known before the creation, so somebody can give that too.
        if own = some i then args := args.set! i place
        else if role == .person || (← chance 10) then args := args.set! i (← if ← chance 60 then pure creator else among people 1)
        -- Nothing but a `require` keeps somebody from giving the same token twice. Every fifth beginning tries it, so that a
        -- search that finds nothing has seen it.
        else if k > 0 && (← chance (if out.size % 5 = 4 then 70 else 5)) then args := args.set! i (100 + (← below k))
        else
          args := args.set! i token
          k := k+1
          purse := if role == .made then purse.filter (·.1.1 != token)
            else if tokens.contains token then purse else purse ++ people.toList.map fun x => ((token,x),10^30)
    -- Without arguments everything starts alike.
    if seen.contains args.toList && !args.isEmpty then continue
    let paid ← if p.creation.payable then among #[0,1,10^18] 0 else pure 0
    let x : Founder := {creator, args := args.toList, purse, paid}
    match x.course p place with
    | some c =>
      seen := args.toList :: seen
      out := out.push c
      last := some x
    | none =>
      if lost.size < 8 then lost := lost.push x
      -- While nothing has succeeded, the constructor can ask for exactly its own address. This is one attempt more and takes no random number,
      -- so that all other attempts stay what they are.
      if out.isEmpty && tries % 6 = 5 then if let some i := places[tries / 6 % places.size]? then
        let asked := (args.set! i place).toList
        if let some c := {x with args := asked}.course p place then
          seen := asked :: seen
          out := out.push c
          last := some {x with args := asked}
  -- With few arguments there are too few different beginnings for the sixth one above, so its own address comes here, once at each place.
  if let some x := last then
    for i in slots.zipIdx.filterMap fun (s,i) => if s.ty == .address then some i else none do
      if out.size < count && !seen.any (·[i]? == some place) then
        if let some c := {x with args := x.args.set i place}.course p place then out := out.push c
  return (out,lost)

/-- Creations that are said to succeed, such as the example in the report of a package: creator, ether, time and arguments of each. They are
played like every guess, so one that does not fit this contract is no beginning. -/
def advised (p : Core.Spec) (text : String) : Array Course := (text.splitOn ";").toArray.filterMap fun x => do
  let creator :: paid :: time :: args ← (x.splitOn " ").mapM (·.toNat?) | none
  if creator = 0 || creator ≥ 2^160 || paid ≥ 2^256 || time ≥ 2^64 then none else
  let others := ((flat p.creation.inputs).zip args).filterMap fun (s,a) => if s.ty == .address then some a else none
  let purse := purses ++ (others.filter fun a => a != 0 && !tokens.contains a).eraseDups.flatMap fun a => people.toList.map fun y => ((a,y),10^30)
  Founder.course p place {creator, args, purse := ((0,creator),max paid (10^30)) :: purse.filter (·.1 != (0,creator)), paid, time}

def beginnings (p : Core.Spec) (count : Nat) : Rand (Array Course) := (·.1) <$> foundings p count

/-- For a constructor that no guess has passed, Z3 looks for the amounts. -/
def founded (p : Core.Spec) (steps : Nat) (z : Z3) (seed : UInt64) : IO (Array Course) := do
  let mut out := #[]
  for x in ((foundings p 20).from seed).2 do
    if out.size ≥ 3 then break
    if let some c ← x.helped z p place steps then out := out.push c
  return out

/-- Several contracts at the addresses from `place` on. An address in a constructor on which it calls methods that one of the others
has is mostly that one. All have the same creator. -/
def families (ps : List Core.Spec) (count : Nat) : Rand (Array Course) := do
  let fresh (known : Array Nat) (slots : List Slot) (zeros : Nat := 30) : Rand (Array Nat) := slots.toArray.mapM fun s => do
    -- Without an amount from the start, a fee or a limit.
    if ← chance zeros then return 0
    match ← number {arena := {starts := #[], callers := #[], score := fun _ => 0}, ways := #[], known := known, addresses := #[], asked := 0} (#[],#[]) with
      | .lit n => return match s.ty.bound with | some b => n % max b 1 | none => n
      | .part .time _ _ more _ => return ({} : World).time + more
      | _ => return 1
  -- By the selector, as on the chain. `receive any()` answers every one.
  let has := (ps.map fun q => (q.any,q.methods.map fun m => EVM.methodID m.canonical)).toArray
  let mut kinds := #[]
  for p in ps do
    let slots := flat p.creation.inputs
    let numbers := fresh (constants p).toArray slots
    let calls := p.called.map fun (t,sig) => (t,EVM.methodID sig.canonical)
    -- The methods that are called on what stands in each argument, from the fields where it lands.
    let mut uses : List (List Nat) := slots.map fun _ => []
    for _ in [0:60] do
      let mut args ← numbers
      for (s,i) in slots.zipIdx do if s.ty == .address then args := args.set! i (1000+i)
      if let .ok g := ({purse := purses} : World).create p 1 place 0 args.toList then
        if let some h := g.world.host place then
          uses := (List.range slots.length).map fun i =>
            let into := h.store.filterMap fun ((t,_),v) => if v = 1000+i then some t else none
            (calls.filterMap fun (t,m) => if into.contains t then some m else none).eraseDups
          break
    kinds := kinds.push (p,slots,numbers,uses,← roles p slots numbers)
  let mut out := #[]
  for k in [0:count*600] do
    if out.size ≥ count || (k ≥ count*60 && !out.isEmpty) then break
    let creator ← among people 1
    let mut w : World := {purse := purses}
    let mut births := []
    let mut k := 0
    for ((p,slots,numbers,uses,roles),i) in kinds.toList.zipIdx do
      for _ in [0:20] do
        let mut args ← numbers
        let mut purse := w.purse
        let mut tokens' := k
        let mut linked : List Nat := []
        for (s,j) in slots.zipIdx do
          if s.ty != .address then continue
          let used := uses[j]?.getD []
          let fits (l : Nat) (used : List Nat) := !used.isEmpty && (has[l]?.any fun (any,own) => any || used.all (own.contains ·))
          -- A token of shares can also be traded, but it belongs where it is minted: where most of its methods are used.
          -- The same contract twice, such as the shares of a pool as one of its coins.
          let twice := out.size % 5 = 4 && (← chance 50)
          let loose := twice || (← chance 10)
          let kin := (List.range ps.length).filterMap fun l =>
            if l != i && fits l used && (loose || uses.all fun u => !fits l u || u.length ≤ used.length) then some (place+l) else none
          let role := (roles.bind (·[j]?)).getD .other
          let free := if twice then (if linked.isEmpty then kin else linked) else kin.filter (!linked.contains ·)
          -- One of two arguments of the same kind, such as the tokens of a pool, can be anything else.
          let odds := if (uses.filter (· == used)).length > 1 then 60 else 90
          if !free.isEmpty && (← chance odds) then
            let one ← among free.toArray place
            args := args.set! j one
            linked := one :: linked
          else if role == .person then args := args.set! j (← if ← chance 60 then pure creator else among people 1)
          else
            args := args.set! j (100+tokens')
            purse := if role == .made then purse.filter (·.1.1 != 100+tokens')
              else if tokens.contains (100+tokens') then purse else purse ++ people.toList.map fun x => ((100+tokens',x),10^30)
            tokens' := tokens'+1
        if let .ok g := {w with purse := purse}.create p creator (place+i) 0 args.toList then
          if let some (_,b) := g.records.back? then
            w := g.world; births := b :: births; k := tokens'
            break
      if births.length != i+1 then break
    if births.length != ps.length then continue
    let family := births.reverse
    let some first := family.head? | continue
    out := out.push {me := place, birth := first, world := w, family}
  return out

/- ## The command -/

register_option hence.refute.seconds : Nat := {defValue := 20, descr := "how long `refute` searches"}
register_option hence.refute.attempts : Nat := {defValue := 0, descr := "how many attempts each of the searches makes at most, 0 for no limit but the time"}
register_option hence.refute.steps : Nat := {defValue := 100000, descr := "how many steps Z3 may take to find amounts for one order of calls, 0 for no solver"}
register_option hence.refute.jobs : Nat := {defValue := 0, descr := "how many searches run at the same time, 0 for one on each processor"}
register_option hence.refute.creations : String := {defValue := "", descr := "creations to begin with: the numbers of the creator, the ether, the time and the arguments, and a semicolon between two of them"}
register_option hence.refute.seed : Nat := {defValue := 0, descr := "another number gives another search"}
register_option hence.refute.ends : String := {defValue := "", descr := "the methods at which a proof has stopped, with spaces between them: histories that end in one of them come up more often"}

unsafe def evalData (α : Type) (e type : Lean.Expr) : MetaM (Data → α) := do evalExpr (Data → α) (← mkArrow (.const ``Data []) type) e (safety := .unsafe)

/-- How long after its end a search may still work, in milliseconds. A find is made smaller in this time. -/
def grace : Nat := 10000

/-- Searches with several seeds at once. The find with the fewest attempts wins, and not the one that is ready first: the
others go on until they have made as many. So the same file has the same answer for the same number of searches, unless the
time runs out before. -/
def hunt (starts : UInt64 → Array Course) (watched ends : List String) (looks : Bool) (score : Course → Int) (help : Option (Arena → Z3 → Line → IO (Option Line)))
    (unlock : Option (Arena → Z3 → Line → Move → IO (Option Line)))
    (seconds attempts jobs : Nat) (seed : UInt64)
    (found : Option (Z3 → UInt64 → IO (Array Course)) := none) : IO (Array Report × Array (Array Course) × Bool) := do
  let alone ← IO.mkRef false
  let fewest ← IO.mkRef (if attempts = 0 then 2^62 else attempts)
  let guessed := (Array.range jobs).map fun k => starts (seed + k.toUInt64)
  let begins ← match found, guessed.all (·.isEmpty) with
    | some found, true => match ← Z3.start 8000 with
      | some z =>
        let xs ← found z seed
        z.stop
        pure (guessed.map fun _ => xs)
      | none => pure guessed
    | _, _ => pure guessed
  let tasks ← (Array.range jobs).mapM fun k => IO.asTask (prio := .dedicated) do
    let a : Arena := {starts := begins[k]!, callers := people, score := score, watched := watched, looks := looks, ends := ends}
    let z ← if help.isSome then Z3.start (1000*seconds) else pure none
    if help.isSome && z.isNone then alone.set true
    let help := do let f ← help; let z ← z; return f a z
    let unlock := do let f ← unlock; let z ← z; return f a z
    let r ← exploreWith a help unlock (seed + k.toUInt64) (1000*seconds) fun n => return n > (← fewest.get)
    if let some z := z then z.stop
    if r.line.isSome then fewest.modify (min r.attempts)
    return r
  -- A thread looks at the clock between its steps. If one step takes very long, nobody waits for it.
  let last := (← IO.monoMsNow) + 1000*seconds + grace
  while (← tasks.anyM fun t => return !(← IO.hasFinished t)) && (← IO.monoMsNow) < last do IO.sleep 10
  let rs ← tasks.mapM fun t => do
    if ← IO.hasFinished t then IO.ofExcept (← IO.wait t) else return {late := true}
  return (rs,begins,← alone.get)

/-- The processors that this process may use. -/
def processors : IO Nat := do
  try
    let out ← IO.Process.output {cmd := "nproc"}
    return max 1 (out.stdout.trimAscii.toString.toNat?.getD 2)
  catch _ => return 2

/-- What a search has done. -/
structure Effort where
  ms : Nat
  attempts : Nat
  /-- New calls, those that failed included. -/
  calls : Nat
  callers : Nat
  longest : Nat
  searches : Nat
  /-- The amounts of the find came from the solver. -/
  helped : Bool := false
  /-- The solver was wanted and did not start. -/
  alone : Bool := false
  /-- So many threads did not end in time. -/
  late : Nat := 0
  /-- The calls besides `longest`, with which people give and approve tokens. 0 if no contract of the statement is a token. -/
  spare : Nat := 0
  /-- Source lines required to evaluate an implicit write during invariant search. -/
  requiredRules : List Nat := []

def Effort.scope (e : Effort) : String :=
  if e.requiredRules.isEmpty then "" else
    " The search uses these invariant lines to determine implicit values (" ++ String.intercalate ", " (e.requiredRules.map toString) ++
    "). It cannot find violations of those rules."

def Effort.text (e : Effort) : String :=
  s!"{e.attempts} histories with up to {e.longest} calls {if e.spare = 0 then "" else s!"and {e.spare} more to give and approve tokens "}by {e.callers} callers, one of them repeated up to {mostCalls} times, {e.calls} calls tried, {(e.ms + 500) / 1000} s on {e.searches} threads" ++ (if e.helped then ", with amounts from Z3" else if e.alone then ". Z3 did not start, so amounts were only tried at random" else "") ++
    if e.late = 0 then "" else s!". {e.late} of the {e.searches} threads did not end in time, and what they tried is not counted"

/-- What a search has ended with. -/
inductive Verdict where
  /-- The statement is false, and `name` is the theorem that says so. -/
  | refuted (name : Name) (x : Counterexample) (effort : Effort)
  /-- Nothing was found. That does not show that the statement is true. -/
  | nothing (effort : Effort)
  /-- The search cannot start: the statement or the contract has a form that it does not know. -/
  | cannot (why : MessageData)

/-- What a statement speaks about. -/
inductive Scope where
  /-- `∀ h : Life p, …` -/
  | life
  /-- `∀ h : Together p, …`, all contracts of a family. -/
  | together
  /-- `∀ h g : Together p, h ≤ g → …`, two moments of one history. -/
  | moments
  deriving BEq

/-- A statement about all histories: the contracts, the type of the histories and what is said about each. -/
structure Asked where
  /-- The specification, or the function that gives one for each contract. -/
  spec : Lean.Expr
  life : Lean.Expr
  body : Lean.Expr
  scope : Scope := .life
  /-- The names of the bound histories. -/
  vars : List Name := []

def asked? (statement : Lean.Expr) : MetaM (Option Asked) := do
  let .forallE n life body _ := (← whnf statement).cleanupAnnotations | return none
  let known (e : Lean.Expr) : Bool := !e.hasLooseBVars && !e.hasFVar
  match (← whnfR life).getAppFn.constName?, (← whnfR life).getAppArgs with
  | some ``Life, #[spec] => return if known spec then some {spec, life, body, vars := [n]} else none
  | some ``Together, #[_,_,spec,_] =>
    unless known spec do return none
    let one : Asked := {spec, life, body, scope := .together, vars := [n]}
    let .forallE m life' rest _ := body.consumeMData | return some one
    if life'.hasLooseBVars || !(← isDefEq life life') then return some one
    let .forallE _ le rest _ := rest.consumeMData | return some one
    unless le.isAppOfArity ``LE.le 4 && le.getAppArgs[2]? == some (.bvar 1) && le.getAppArgs[3]? == some (.bvar 0) do return some one
    let both ← mkAppOptM ``Moments #[none,none,spec,none]
    let body ← withLocalDeclD `m both fun x => do
      let body := rest.instantiateRev #[← mkAppM ``Moments.before #[x],← mkAppM ``Moments.after #[x],← mkAppM ``Moments.later #[x]]
      return body.abstract #[x]
    return some {spec, life := both, body, scope := .moments, vars := [n,m]}
  | _, _ => return none

def noHistory : MessageData :=
  "the statement does not begin with all histories of one contract, `∀ h : Life p, …`, or of several, `∀ h : Both, …` or `∀ h g : Both, h ≤ g → …`"

/-- The type and the constant of the data in the proof, and that they are accepted. -/
def Asked.data (a : Asked) : Lean.Expr := .const (if a.scope == .life then ``Story else ``Saga) []
def Asked.good (a : Asked) (t : Lean.Expr) : MetaM Lean.Expr := do
  mkEq (← mkAppM (if a.scope == .life then ``Story.good else ``Saga.good) #[a.spec,t]) (.const ``Bool.true [])
def Asked.history (a : Asked) (t cut good : Lean.Expr) : MetaM Lean.Expr := match a.scope with
  | .life => mkAppM ``Story.life #[t,good]
  | .together => mkAppM ``Saga.together #[t,good]
  | .moments => mkAppM ``Saga.moments #[t,cut,good]
/-- What the statement `all` says about this history. -/
def Asked.apply (a : Asked) (all h : Lean.Expr) : MetaM Lean.Expr := do
  if a.scope != .moments then return mkApp all h
  return mkAppN all #[← mkAppM ``Moments.before #[h],← mkAppM ``Moments.after #[h],← mkAppM ``Moments.later #[h]]

/-- `fun data => k cast life`, where the life is that of the data. The search does not check the data, so in place of the
proof there is `lcProof`, and only an unsafe definition can hold this term. The library has no function that does this: its
compiled code would not be that of its definition, and a proof by `native_decide` could use the difference. -/
def Asked.guess (a : Asked) (k : Lean.Expr → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD `d (.const ``Data []) fun d => withLocalDeclD `h a.life fun h => do
    let t := mkApp (.const (if a.scope == .life then ``Data.toStory else ``Data.toSaga) []) d
    let life ← a.history t (mkApp (.const ``Data.cut []) d) (mkApp (.const ``lcProof []) (← a.good t))
    mkLambdaFVars #[d] (mkApp (← mkLambdaFVars #[h] (← k (mkApp (.const ``Data.cast []) d) h)) life)

/-- Whether the data is accepted, computed. -/
def Asked.check (a : Asked) : MetaM (Data → Bool) := do
  let f ← withLocalDeclD `d (.const ``Data []) fun d => do
    let some (_,good,_) := (← a.good (mkApp (.const (if a.scope == .life then ``Data.toStory else ``Data.toSaga) []) d)).eq? | throwError "no check"
    mkLambdaFVars #[d] good
  unsafe evalData Bool f (.const ``Bool [])

/-- The contracts in their order, with the names that the statement has for them. -/
def Asked.contracts (a : Asked) : MetaM (List (String × Core.Spec)) := do
  if a.scope == .life then
    let p ← unsafe evalExpr Core.Spec (.const ``Core.Spec []) a.spec
    return [(p.name,p)]
  let ty := mkApp (.const ``List [0]) (.const ``Core.Spec [])
  let members ← mkAppOptM ``Family.members #[none,a.spec,none]
  let ps ← unsafe evalExpr (List Core.Spec) ty (← mkAppM ``List.map #[a.spec,members])
  let rec names (e : Lean.Expr) (fuel : Nat) : MetaM (List String) := do
    match fuel, (← whnf e).getAppFn.constName?, (← whnf e).getAppArgs with
    | n+1, some ``List.cons, #[_,x,rest] => return (match (← whnf x).constName? with | some (.str _ s) => s | _ => "") :: (← names rest n)
    | _, _, _ => return []
  return (← names members ps.length).zip ps |>.map fun (n,p) => (if n.isEmpty then p.name else n,p)

/-- A course as data. For two moments there is one for each earlier moment. -/
def Asked.datas (a : Asked) (x : Course) : List Data := match a.scope with
  | .life => [.story x.story]
  | .together => [.saga x.saga 0]
  | .moments => let t := x.saga; (List.range (t.scene.length+1)).map (Data.saga t)

/-- The fields that a statement speaks about, also in definitions of its own. The empty name stands for what people have. -/
partial def mentioned (e : Lean.Expr) : MetaM (List String) := do
  let env ← getEnv
  let rec go (e : Lean.Expr) (seen : NameSet × List String) : MetaM (NameSet × List String) := do
    let mut (names,out) := seen
    for c in e.getUsedConstants do
      if names.contains c then continue
      names := names.insert c
      if ([``Life.gain,``Life.gainAfter,``Together.gain].contains c || c matches .str _ "ether") then out := "" :: out
      else if let .str (.str _ "State") field := c then
        -- The field `shares` of the entity `Holder` is `Holder_shares` there and `Holder.shares` in the storage.
        let parts := field.splitOn "_"
        out := field :: (List.range (parts.length-1)).map (fun i => "_".intercalate (parts.take (i+1)) ++ "." ++ "_".intercalate (parts.drop (i+1))) ++ out
      else if c.getRoot == `Init || c.getRoot == `Std || c.getRoot == `Lean || (c matches .str _ "spec" | .str _ "view" | .str _ "model") then continue
      else if (env.getModuleIdxFor? c).any (fun i => !(`Hence).isPrefixOf (env.header.moduleNames[i.toNat]!) && [`Init,`Std,`Lean].contains (env.header.moduleNames[i.toNat]!).getRoot) then continue
      else if let some (.defnInfo d) := env.find? c then (names,out) ← go d.value (names,out)
    return (names,out)
  return (← go e ({},[])).2.eraseDups

/-- Whether a statement speaks about the calls of a history and not only about its states, also in definitions of its own. -/
def seesCalls (e : Lean.Expr) : MetaM Bool := do
  let env ← getEnv
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  repeat
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    if [``Life.calls,``Life.turns,``Life.entries,``Together.calls].contains c then return true
    if (env.getModuleIdxFor? c).any fun i => [`Init,`Std,`Lean,`Hence].contains (env.header.moduleNames[i.toNat]!).getRoot then continue
    if c matches .str _ "spec" | .str _ "view" | .str _ "model" then continue
    if let some (.defnInfo d) := env.find? c then todo := d.value.getUsedConstants.toList ++ todo
  return false

/-- Ends the message if nobody could create the contracts. -/
def noStart : String := "so there is nothing to start from"

/-- A history for which the score is positive. `none` if nothing was found. -/
def Asked.search (a : Asked) (ps : List Core.Spec) (score : Data → Int) (good : Data → Bool) (ways : Option (Story → Ways) := none) :
    MetaM (Except MessageData (Option (Line × Course × Data) × Effort)) := do
  let p := ps.headD default
  let score (d : Data) : Int := if d.outlived then ruledOut else score d
  let measure (x : Course) : Int := over (a.datas x) score
  let o ← getOptions
  let jobs ← match hence.refute.jobs.get o with | 0 => processors | n => pure n
  let begun ← IO.monoMsNow
  let given := if a.scope == .life then advised p (hence.refute.creations.get o) else #[]
  let (rs,starts,alone) ← hunt (fun k => given ++ (if a.scope == .life then beginnings p 20 else families ps 40).from (0x9E3779B97F4A7C15 * (k+7))) (← mentioned a.body) ((hence.refute.ends.get o).splitOn " " |>.filter (· != "")) (← seesCalls a.body) measure
    (ways.map fun f a z l => solved z a p f l (hence.refute.steps.get o))
    (ways.map fun _ a z l m => unlocked z a p l m (hence.refute.steps.get o)) (hence.refute.seconds.get o) (hence.refute.attempts.get o) jobs (1001 * (hence.refute.seed.get o).toUInt64)
    (if a.scope == .life then some (founded p (hence.refute.steps.get o)) else none)
  let arena : Arena := {starts := #[], callers := people, score := fun _ => 0}
  let effort : Effort := ⟨(← IO.monoMsNow) - begun,(rs.map (·.attempts)).sum,(rs.map (·.calls)).sum,people.size,arena.longest,jobs,false,alone,(rs.filter (·.late)).size,if ps.any tokenLike then arena.spare else 0,[]⟩
  if starts.all (·.isEmpty) then
    return .error (if a.scope == .life then m!"no call of the constructor of {p.name} succeeded, {noStart}"
      else m!"{", ".intercalate (ps.map (·.name))} could not be created together, {noStart}")
  let mut first : Option Nat := none
  for i in [0:rs.size] do
    let some r := rs[i]? | continue
    if r.line.isSome && (first.bind (rs[·]?)).all (r.attempts < ·.attempts) then first := some i
  let some k := first | return .ok (none,effort)
  let some l := rs[k]?.bind (·.line) | return .ok (none,effort)
  let (l,x) := replay {starts := starts[k]!, callers := people, score := measure} l
  let some (_,d) := most (a.datas x) score | return .ok (none,effort)
  unless good d do
    return .error m!"the search found calls that the meaning of the specification does not accept. This is an error of Hence"
  return .ok (some (l,x,d),{effort with helped := (rs[k]?.map (·.helped)).getD false})

/-- The text of a statement whose parts have names. -/
def unfolded (e : Lean.Expr) : MetaM Lean.Expr := do
  if (← whnfR e).isForall then return e
  return (← Meta.unfoldDefinition? e).getD e

def isDecidable (e : Lean.Expr) : MetaM Bool := do
  try discard <| synthInstance (← mkAppM ``Decidable #[e]); return true catch _ => return false

/-- Somebody's gain in a claim: who, of which token, and after how many calls it counts. -/
structure Gained where
  group : List Nat
  token : Nat
  after : Nat := 0
  /-- The creation counts too. -/
  whole : Bool := true
  /-- It stands on the right side, as in `0 ≤ h.gain G ether`. -/
  right : Bool := false
  /-- The variable of the statement that says after how many calls. -/
  start : Option Name := none

/-- The last claim behind all premises, with its two sides if it compares numbers. -/
partial def Asked.claim (a : Asked) (t : Data) (e : Lean.Expr) (values : Array (Lean.Expr × Lean.Expr)) (h : Lean.Expr) :
    MetaM (String × Option (Int × Int) × Option Gained) := do
  match e with
  | .mdata _ e => a.claim t e values h
  | .forallE n ty b _ =>
    if let .forallE _ mem rest _ := b then
      if let (some ``Membership.mem, #[_,_,_,xs,.bvar 0]) := (mem.getAppFn.constName?,mem.getAppArgs) then
        if !rest.hasLooseBVar 0 then
          for x in ← members xs do
            let e' := ((rest.lowerLooseBVars 1 1).instantiate1 x).headBeta
            if (← fails e') then return ← a.claim t e' values h
    if ← isProp ty then if b.hasLooseBVars then plain e else a.claim t b values h
    else withLocalDeclD n ty fun x => a.claim t (b.instantiate1 x) values h
  | _ =>
    if let (some c,args) := (e.getAppFn.constName?,e.getAppArgs) then
      if [``LE.le,``LT.lt,``Eq,``GE.ge,``GT.gt].contains c && args.size ≥ 3 then
        if let (some x,some y) := (← side args[args.size-2]!,← side args[args.size-1]!) then
          let who ← match ← gained args[args.size-2]! with
            | some g => pure (some g)
            | none => return (← text e,some (x,y),(← gained args[args.size-1]!).map ({· with right := true}))
          return (← text e,some (x,y),who)
    plain e
where
  text (e : Lean.Expr) : MetaM String := do
    let [n,m] := a.vars | return (← ppExpr e).pretty 100
    -- The two moments have the names of the statement.
    let one ← inferType (← mkAppM ``Moments.before #[h])
    withLocalDeclD n.eraseMacroScopes one fun x => withLocalDeclD m.eraseMacroScopes one fun y => do
        let e := e.replace fun e => if e.isAppOf ``Moments.before then some x else if e.isAppOf ``Moments.after then some y else none
        return (← ppExpr e).pretty 100
  /-- The members of a list that is written out. -/
  members (xs : Lean.Expr) : MetaM (List Lean.Expr) := do
    match (← whnf xs).getAppFn.constName?, (← whnf xs).getAppArgs with
    | some ``List.cons, #[_,x,rest] => return x :: (← members rest)
    | _, _ => return []
  fails (e : Lean.Expr) : MetaM Bool := do
    try
      let f ← a.guess fun t h' => broken t ((e.replaceFVars (values.map (·.1)) (values.map (·.2))).replaceFVar h h')
      return 0 < (← unsafe evalData Int f (.const ``Int [])) t
    catch _ => return false
  plain (e : Lean.Expr) : MetaM (String × Option (Int × Int) × Option Gained) := return (← text e,none,none)
  /-- The value of an expression in this history. -/
  value (α : Type) (ty x : Lean.Expr) : MetaM (Option α) := do
    let x := x.replaceFVars (values.map (·.1)) (values.map (·.2))
    if x.hasAnyFVar (· != h.fvarId!) then return none
    let f ← a.guess fun _ h' => return x.replaceFVar h h'
    return some ((← unsafe evalData α f ty) t)
  gained (x : Lean.Expr) : MetaM (Option Gained) := do
    let nat := .const ``Nat []
    let of (g token n : Lean.Expr) (whole : Bool) : MetaM (Option Gained) := do
      let some g ← value (List Nat) (mkApp (.const ``List [0]) nat) g | return none
      let some token ← value Nat nat token | return none
      let some k ← value Nat nat n | return none
      let start ← if n.isFVar then some <$> n.fvarId!.getUserName else pure none
      return some {group := g, token, after := k, whole, start}
    match x.getAppFn.constName?, x.getAppArgs.toList.reverse with
    | some ``Life.gain, token :: g :: _ | some ``Together.gain, token :: g :: _ => of g token (toExpr (0 : Nat)) true
    | some ``Life.gainAfter, token :: g :: n :: _ => of g token n false
    | _, _ => return none
  side (x : Lean.Expr) : MetaM (Option Int) := do
    let x := x.replaceFVars (values.map (·.1)) (values.map (·.2))
    if x.hasAnyFVar (· != h.fvarId!) then return none
    let ty ← whnfR (← inferType x)
    let x ← if ty.isConstOf ``Nat then mkAppM ``Int.ofNat #[x] else if ty.isConstOf ``Int then pure x else return none
    let f ← a.guess fun _ h' => return x.replaceFVar h h'
    return some ((← unsafe evalData Int f (.const ``Int [])) t)

/-- For `h.solvent i j owed`, broken for these `users`: what the contract owes each of them, and what it has. -/
unsafe def Asked.debts (a : Asked) (t : Data) (e users h : Lean.Expr) : MetaM (Option (String × String × List Nat × Nat)) := do
  unless e.isAppOf `Hence.Core.Spec.Together.solvent && e.getAppNumArgs ≥ 4 do return none
  let args := e.getAppArgs
  let member (x : Lean.Expr) : MetaM String := return match (← whnf x).constName? with | some (.str _ n) => n | _ => "it"
  let some e ← Meta.unfoldDefinition? e | return none
  let some e ← Meta.unfoldDefinition? e | return none
  let .forallE _ _ (.forallE _ _ (.forallE _ _ claim _) _) _ := e | return none
  let (``LE.le,#[_,_,all,has]) := (claim.instantiate #[users,users,users]).getAppFnArgs | return none
  let (``List.sum,parts) := all.getAppFnArgs | return none
  let nat := .const ``Nat []
  let value (α : Type) (ty x : Lean.Expr) : MetaM α := do
    return (← evalData α (← a.guess fun _ h' => return x.replaceFVar h h') ty) t
  return some (← member args[args.size-4]!,← member args[args.size-3]!,← value (List Nat) (mkApp (.const ``List [0]) nat) parts.back!,← value Nat nat has)

/-- The statement uses the variable as an address: it is compared with a sender or the contract, is a member of a group, or is
the key of a table at a place for an address. A count can have the same value as an address by chance. -/
partial def isPerson (ps : List Core.Spec) (x e : Lean.Expr) : Bool :=
  (e.find? fun e => match e.getAppFn.constName?, e.getAppArgs with
    | some ``Eq, #[_,a,b] | some ``Ne, #[_,a,b] => (a == x && speaks b) || (b == x && speaks a)
    | some ``List.cons, #[_,a,_] => a == x && !keyed.any (·.any (· == e))
    -- a table by its readable name, as in `h.now.Account_units a`
    | some (.str (.str _ "State") f), args => (ps.flatMap (·.tables)).any fun t => t.name.replace "." "_" == f &&
        (t.keys.zip (args.toList.drop 1)).any fun (ty,k) => ty == .address && k == x
    | _, args => (table? args).any fun (t,ks) => (t.keys.zip ks).any fun (ty,k) => ty == .address && k == x).isSome
where
  speaks (e : Lean.Expr) : Bool := (e.find? fun e => e.isConstOf ``Ctx.sender || e.isConstOf ``Life.me || e.isConstOf ``Together.me).isSome
  members (e : Lean.Expr) : List Lean.Expr := match e.getAppFn.constName?, e.getAppArgs with
    | some ``List.cons, #[_,a,b] => a :: members b
    | _, _ => []
  table? (args : Array Lean.Expr) : Option (Spec.Table × List Lean.Expr) := do
    guard (args.size ≥ 2)
    let .lit (.strVal t) := args[args.size-2]! | none
    return (← (ps.flatMap (·.tables)).find? (·.name == t),members args.back!)
  /-- The lists of keys, with their ends, that stand behind the name of a table. -/
  keyed : List (List Lean.Expr) := Id.run do
    let mut out := []
    let mut todo := [e]
    while !todo.isEmpty do
      let some y := todo.head? | break
      todo := todo.tail
      let args := y.getAppArgs
      if (table? args).isSome then out := tails args.back! :: out
      todo := (match y with
        | .app f a => [f,a] | .lam _ t b _ | .forallE _ t b _ => [t,b] | .mdata _ b => [b] | .proj _ _ b => [b]
        | .letE _ t v b _ => [t,v,b] | _ => []) ++ todo
    return out
  tails (e : Lean.Expr) : List Lean.Expr := match e.getAppFn.constName?, e.getAppArgs with
    | some ``List.cons, #[_,_,b] => e :: tails b
    | _, _ => []

/-- Searches a history that breaks the statement. With one it adds the theorem `name`, which is the negation. -/
unsafe def seekUnsafe (name : Name) (statement : Lean.Expr) (known : Option (Data × Effort) := none)
    (payments : List (Nat × Funding) := []) : MetaM Verdict := do
  let some a ← asked? statement | return .cannot noHistory
  let ps ← a.contracts
  let int := .const ``Int []
  let score ← try evalData Int (← a.guess fun t h => broken t (a.body.instantiate1 h)) int
    catch e => return .cannot e.toMessageData
  let ints := mkApp (.const ``List [0]) (mkApp (.const ``List [0]) int)
  let ways : Option (Story → Ways) ← if a.scope != .life || hence.refute.steps.get (← getOptions) = 0 then pure none else
    try some <$> (· ∘ Data.story) <$> evalData Ways (← a.guess fun t h => ways t (a.body.instantiate1 h)) ints
    catch _ => pure none
  let (d,effort,extra) ← match known with
    | some (data,cost) => pure (data,cost,payments)
    | none => match ← a.search (ps.map (·.2)) score (← a.check) ways with
      | .ok (some (_,course,d),effort) => pure (d,effort,course.payments)
      | .ok (none,effort) => return .nothing effort
      | .error why => return .cannot why
  -- The proof: the statement gives this life, and there it is false.
  let story := name ++ `story
  addAndCompile <| .defnDecl {name := story, levelParams := [], type := a.data, value := d.quote, hints := .regular 0, safety := .safe}
  let native (e : Lean.Expr) : MetaM Lean.Expr := do
    let g ← mkFreshExprSyntheticOpaqueMVar e
    let rest ← Term.TermElabM.run' <| Tactic.run g.mvarId! <| Tactic.evalTactic (← `(tactic| native_decide))
    unless rest.isEmpty do throwError "the counterexample could not be checked"
    instantiateMVars g
  let good ← a.good (.const story [])
  let good ← mkAuxTheorem good (← native good)
  let at_ ← a.history (.const story []) (toExpr d.cut) good
  let (values,proof) ← withLocalDeclD `all statement fun all => do
    let mut h ← a.apply all at_
    let mut e := a.body.instantiate1 at_
    let mut values : Array (Name × Lean.Expr × Bool) := #[]
    repeat
      let e' := e.headBeta
      match e' with
      | .forallE n t b bi =>
        -- The last part can be decided as a whole. Before it stand values that have to be chosen.
        if ← isDecidable e' then e := e'; break
        if ← isProp t then
          h := mkApp h (← mkAuxTheorem t (← native t)); e := b.instantiate1 h
        else
          let term ← withLocalDeclD `d (.const ``Data []) fun s => do
            let f ← withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← broken (mkApp (.const ``Data.cast []) s) (b.instantiate1 x))
            let best ← mkAppM ``most #[← mkAppOptM ``Tried.tries #[t,none,mkApp (.const ``Data.cast []) s],f]
            let quote ← withLocalDeclD `v (← mkAppM ``Prod #[int,t]) fun v => do
              mkLambdaFVars #[v] (← mkAppM ``toExpr #[← mkAppM ``Prod.snd #[v]])
            mkLambdaFVars #[s] (← mkAppM ``Option.getD #[← mkAppM ``Option.map #[quote,best],← mkAppM ``toExpr #[toExpr (0 : Nat)]])
          let v := (← evalData Lean.Expr term (.const ``Lean.Expr [])) d
          -- The type says it, or the place where it is used.
          let person ← if t.isConstOf ``Address then pure true else withLocalDecl n bi t fun x => return isPerson (ps.map (·.2)) x (← unfolded (b.instantiate1 x))
          values := values.push (n,v,person)
          h := mkApp h v; e := b.instantiate1 v
      | _ =>
        if ← isDecidable e' then e := e'; break
        if let some u ← Meta.unfoldDefinition? e' then e := u else throwError "this part cannot be decided: {e'}"
    let no ← mkAuxTheorem (← mkAppM ``Not #[e]) (← native (← mkAppM ``Not #[e]))
    return (values,← mkLambdaFVars #[all] (mkApp no h))
  addDecl <| .thmDecl {name := name, levelParams := [], type := ← mkAppM ``Not #[statement], value := ← instantiateMVars proof}
  -- The report.
  let number? (v : Lean.Expr) : MetaM (Option Nat) := do
    unless (← whnfR (← inferType v)).isConstOf ``Nat do return none
    return some (← evalExpr Nat (.const ``Nat []) v)
  let group? (v : Lean.Expr) : MetaM (Option (List Nat)) := do
    let ty ← whnf (← inferType v)
    unless ty.isAppOfArity ``List 1 do return none
    unless (← whnf ty.appArg!).isConstOf ``Nat do return none
    return some (← evalExpr (List Nat) (mkApp (.const ``List [0]) (.const ``Nat [])) v)
  let numbers ← values.mapM fun (n,v,person) => return (n.eraseMacroScopes.toString,← number? v,(← ppExpr v).pretty,person)
  let people := d.people
  let given_ := numbers.toList.filterMap fun (n,v,_,person) => v.bind fun v => if person && people.contains v then some (v,n) else none
  let ns := d.names ps given_
  let (claim,sides,gained) ← withLocalDeclD `h a.life fun h => do
    let rec go (e : Lean.Expr) (k : Nat) (vs : Array (Lean.Expr × Lean.Expr)) : MetaM (String × Option (Int × Int) × Option Gained) := do
      match e, values[k]? with
      | .forallE n ty b _, some (_,v,_) =>
        if ← isProp ty then if b.hasLooseBVars then a.claim d e vs h else go b k vs
        else withLocalDeclD n ty fun x => go (b.instantiate1 x) (k+1) (vs.push (x,v))
      | _, _ => a.claim d e vs h
    go (a.body.instantiate1 h) 0 #[]
  -- A person is told once, by the name.
  let groups ← values.filterMapM fun (n,v,_) => return (← group? v).map fun g => (n.eraseMacroScopes.toString,", ".intercalate (g.map ns.of))
  let said := groups.toList ++ (numbers.toList.filter fun (n,_) => !groups.any (·.1 == n)).filterMap fun (n,v,s,person) =>
    -- The sentence about the gain says in which calls it counts.
    if gained.any (fun g => g.start.any (·.eraseMacroScopes.toString == n)) then none
    else if person && v.any fun v => List.lookup v ns == some n then none else some (n,if person then (v.bind fun v => List.lookup v ns).getD s else s)
  -- Who would get nothing says more than that a sum is too large.
  let owing ← match values.back? with
    | some (_,v,_) => do match ← group? v with
      | some users => withLocalDeclD `h a.life fun h => do
        let mut e := (a.body.instantiate1 h).headBeta
        repeat
          let .forallE _ ty b _ := e | break
          if b.hasLooseBVars || !(← isProp ty) then break
          e := b.headBeta
        return (← a.debts d e v h).map (users,·)
      | none => pure none
    | none => pure none
  let short := owing.map fun (users,one,coin,debts,has) =>
    let who := (users.zip debts).filter (·.2 != 0) |>.map fun (u,n) => s!"{ns.of u} {n}"
    s!"{one} owes {", ".intercalate who.dropLast}{if who.length > 1 then " and " else ""}{who.getLastD ""}" ++
      s!"{if who.length > 1 then s!", which is {debts.sum}," else ""} and has {has} of {coin}: {debts.sum - has} too little. So {claim} does not hold"
  let plain := short <|> match gained, sides with
    | some g, some (x,y) =>
      let (x,y) := if g.right then (y,x) else (x,y)
      let who := " and ".intercalate (g.group.map ns.of)
      let what := List.lookup g.token (ethers ++ ns) |>.getD (toString g.token)
      some <| s!"{who} {if g.group.length = 1 then "has" else "have"} {if x < 0 then "lost" else "gained"} {x.natAbs} of {what}" ++
        (if g.whole then "" else if g.after + 1 = d.cast.calls then s!" in call {g.after + 1}" else s!" in calls {g.after + 1} to {d.cast.calls}") ++
        (if claim.contains '≤' && !g.right then if y = 0 then ". The statement allows no gain" else s!". The statement allows at most {y}" else "")
    | _, _ => none
  let since := (gained.map (·.after)).getD 0
  let report := d.report ps ns a.vars since extra
  return .refuted name {report with stands := report.stands ++ said, claim, sides, plain} effort

/-- Looks for a history that breaks the statement. If one is `known`, there is no search, and only the proof is left. -/
@[implemented_by seekUnsafe]
opaque seek (name : Name) (statement : Lean.Expr) (known : Option (Data × Effort) := none)
    (payments : List (Nat × Funding) := []) : MetaM Verdict

/-- Whether a statement about a history has no premises, also after its definitions are written out. -/
partial def bare (e : Lean.Expr) : MetaM Bool := do
  match ← whnf e with
  | .forallE n ty b _ => if ← isProp ty then return false else withLocalDeclD n ty fun x => bare (b.instantiate1 x)
  | _ => return true

/-- The statement with `False` in the place of its claim. It says that no history meets the premises. What is a premise is decided as in `broken`. -/
partial def emptied (e : Lean.Expr) : MetaM Lean.Expr := do
  match (← instantiateMVars e).headBeta with
  | .mdata _ e => emptied e
  | .letE _ _ v b _ => emptied (b.instantiate1 v)
  | .forallE n t b bi =>
    -- `p → False` says that `p` never happens. This is the claim and no premise.
    if b.isConstOf ``False && (← isProp t) then return .const ``False []
    withLocalDecl n bi t fun x => do mkForallFVars #[x] (← emptied (b.instantiate1 x))
  | e =>
    if let some e' ← Meta.unfoldDefinition? e then if (← whnfCore e').isForall then return ← emptied (← whnfCore e')
    return .const ``False []

/-- Searches a history that meets all premises of the statement, with at least one call, and in which nobody replaces the code. A theorem
without such a history says nothing. `none` if nothing was found. A statement without premises says something as soon as somebody can create the contract. The
search does not follow every call, such as one that creates another contract, so there the creation is enough if no call is found.

With a `name` it also adds the theorem that the premises are met, `¬ emptied statement`, and only what Lean accepts is an answer. -/
unsafe def meetsUnsafe (statement : Lean.Expr) (name : Option Name := none) : MetaM (Except MessageData (Option Counterexample)) := do
  let some a ← asked? statement | return .error noHistory
  let ps ← a.contracts
  let int := .const ``Int []
  let score ← try evalData Int (← a.guess fun t h => broken t (a.body.instantiate1 h) (met := true)) int
    catch e => return .error e.toMessageData
  let search (alone : Bool) := do a.search (ps.map (·.2)) (fun d => if d.steps.any (replaced ·.after) then ruledOut else if d.cast.calls = 0 && !alone then min 0 (score d) else score d) (← a.check)
  let found ← match ← search false with
    | .ok (none,_) => if ← withLocalDeclD `h a.life fun h => bare (a.body.instantiate1 h) then search true else return .ok none
    | r => pure r
  match found with
  | .error why => return .error why
  | .ok (none,_) => return .ok none
  | .ok (some (_,course,d),effort) =>
    if let some n := name then
      match ← seekUnsafe n (← emptied statement) (some (d,effort)) with
      | .refuted .. => pure ()
      | .cannot why => return .error m!"a history was found, and Lean does not accept it as an example. {why}"
      | .nothing _ => return .error "a history was found, and Lean does not accept it as an example"
    return .ok (some (d.report ps (d.names ps []) a.vars 0 course.payments))

@[implemented_by meetsUnsafe]
opaque meets (statement : Lean.Expr) (name : Option Name := none) : MetaM (Except MessageData (Option Counterexample))

/-- `refute name : statement` adds the theorem `name : ¬ statement`, if a history is found that breaks it. -/
elab "refute " name:ident " : " t:term : command => Command.liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let e ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  match ← seek ((← getCurrNamespace) ++ name.getId) (← instantiateMVars e) with
  | .refuted _ x e => logInfoAt name m!"false: {x.needs}\n{x.text}\n  found after {e.text}"
  | .nothing n => logInfoAt name m!"not decided. No counterexample was found among {n.text}. That is not a proof: there can still be one"
  | .cannot why => logErrorAt name why

/-- `meets statement` shows a history that fulfils its premises. -/
elab "meets " t:term : command => Command.liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let e ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  match ← meets (← instantiateMVars e) with
  | .ok (some x) => logInfoAt t m!"the premises can be met\n{x.text}"
  | .ok none => logWarningAt t "no history was found that meets the premises. If there is none, the statement says nothing"
  | .error why => logErrorAt t why

end Hence.Core.Refute
