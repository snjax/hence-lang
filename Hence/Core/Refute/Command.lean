import Hence.Core.Refute.Search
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
  tries : Story → List α

/-- The people who take part. -/
def Story.people (t : Story) : List Nat := (t.entries.map (·.ctx.sender)).eraseDups

instance : Tried Nat := ⟨fun t => List.range (t.entries.length+1) ++ t.people.filter (t.entries.length < ·)⟩
instance : Tried (List Nat) := ⟨fun t => t.people.map ([·])⟩

/-- `b` counts only where the premise holds. Otherwise it is better to be nearer to the premise. -/
def premise (a : Int) (b : Unit → Int) : Int := if 0 < a then -a - 2^300 else b ()

def far (a b : Int) : Int := if a ≤ b then b - a else a - b

/-- The largest value, and where it stands. -/
def most {α : Type} (xs : List α) (f : α → Int) : Option (Int × α) := xs.foldl (fun best x =>
  let v := f x
  match best with | some (u,_) => if u < v then some (v,x) else best | none => some (v,x)) none

def over {α : Type} (xs : List α) (f : α → Int) : Int := ((most xs f).map (·.1)).getD (-2^600)

/-- How far a statement about each member of a list is broken. -/
def each {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map fun x => max 0 (f x)).sum

unsafe def Story.guessUnsafe {p : Core.Spec} {α : Type} (t : Story) (_ : α) (f : Life p → α) : α := f (t.life lcProof)

/-- The value for the life that the story describes. The search does not check the story, only the proof does. -/
@[implemented_by Story.guessUnsafe]
def Story.guess {p : Core.Spec} {α : Type} (t : Story) (d : α) (f : Life p → α) : α :=
  if h : t.good p = true then f (t.life h) else d

/-- A term for how far the statement is broken: positive exactly if it is false. `story` is the story of the life. -/
partial def broken (story : Lean.Expr) (e : Lean.Expr) : MetaM Lean.Expr := do
  let int (x : Lean.Expr) : MetaM Lean.Expr := do
    if (← whnfR (← inferType x)).isConstOf ``Nat then mkAppM ``Int.ofNat #[x] else return x
  let number (x : Lean.Expr) : MetaM Bool := do
    let t ← whnfR (← inferType x); return t.isConstOf ``Nat || t.isConstOf ``Int
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ e => broken story e
  | .letE _ _ v b _ => broken story (b.instantiate1 v)
  | .forallE n t b bi =>
    if ← isProp t then
      if b.hasLooseBVars then throwError "the premise {t} is used in the statement behind it"
      let rest ← broken story b
      return ← mkAppM ``premise #[← broken story t,.lam `u (.const ``Unit []) rest .default]
    if let .forallE _ mem rest _ := b then
      if let (some ``Membership.mem, #[_,c,_,xs,.bvar 0]) := (mem.getAppFn.constName?,mem.getAppArgs) then
        if (← whnfR c).isAppOf ``List && !xs.hasLooseBVars && !rest.hasLooseBVar 0 then
          return ← withLocalDecl n bi t fun x => do
            mkAppM ``each #[xs,← mkLambdaFVars #[x] (← broken story ((rest.lowerLooseBVars 1 1).instantiate1 x))]
    withLocalDecl n bi t fun x => do
      let f ← mkLambdaFVars #[x] (← broken story (b.instantiate1 x))
      let tries ← mkAppOptM ``Tried.tries #[t,none,story]
      mkAppM ``over #[tries,f]
  | _ =>
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``And, #[a,b] => mkAppM ``max #[← broken story a,← broken story b]
  | some ``Or, #[a,b] => mkAppM ``min #[← broken story a,← broken story b]
  | some ``LE.le, #[_,_,a,b] | some ``GE.ge, #[_,_,b,a] => if ← number a then mkAppM ``HSub.hSub #[← int a,← int b] else decided e
  | some ``LT.lt, #[_,_,a,b] | some ``GT.gt, #[_,_,b,a] =>
    if ← number a then mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[← int a,← int b],toExpr (1 : Int)] else decided e
  | some ``Eq, #[_,a,b] => if ← number a then mkAppM ``far #[← int a,← int b] else decided e
  | _, _ =>
    -- The name of a statement stands for its text.
    if let some e' ← delta? e then broken story e' else decided e
where
  delta? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some c := e.getAppFn.constName? | return none
    if [``Not,``Iff,``Exists,``Ne,``List.Mem,``Membership.mem].contains c then return none
    let some e' ← Meta.unfoldDefinition? e | return none
    return some e'
  decided (e : Lean.Expr) : MetaM Lean.Expr := do
    let inst ← try synthInstance (← mkAppM ``Decidable #[e]) catch _ =>
      throwError "this part of the statement cannot be evaluated on numbers: {e}"
    return mkApp5 (.const ``ite [1]) (.const ``Int []) e inst (toExpr (0 : Int)) (toExpr (1 : Int))

/- ## Beginnings -/

/-- The addresses of people and of tokens in a search. -/
def people : Array Nat := #[1,2,3]
def tokens : Array Nat := #[100,101,102,103]
def place : Nat := 10

/-- Everybody has enough of everything. -/
def purses : Purse := ((#[0] ++ tokens).flatMap fun a => people.map fun x => ((a,x),10^30)).toList

/-- Constructors that succeed, with addresses of tokens in their order and numbers of the source. -/
def beginnings (p : Core.Spec) (count : Nat) : Rand (Array Course) := do
  let known := (constants p).toArray
  let slots := flat p.creation.inputs
  let mut out := #[]
  for _ in [0:count*40] do
    if out.size ≥ count then break
    let mut args := #[]
    let mut k := 0
    for s in slots do
      if s.ty == .address then
        if ← chance 85 then
          args := args.push (tokens[k % tokens.size]!)
          k := k+1
        else args := args.push (← among people 1)
      else
        match ← number {arena := ⟨#[],#[],fun _ _ _ => true,fun _ => 0,#[],0⟩, ways := #[], known := known, addresses := #[], asked := 0} (#[],#[]) with
        | .lit n => args := args.push (match s.ty.bound with | some b => n % max b 1 | none => n)
        | _ => args := args.push 1
    let paid ← if p.creation.payable then among #[0,1,10^18] 0 else pure 0
    let w : World := {purse := purses}
    if let .ok g := w.create p (← among people 1) place paid args.toList then
      if let some (_,r) := g.records.back? then out := out.push {me := place, birth := r, world := g.world}
  return out

/- ## The command -/

def said (p : Played) : String :=
  let name := match p.deed.input with
    | .method s args => s!"{(s.splitOn "(").headD s}({", ".intercalate (args.map toString)})"
    | _ => "a plain payment"
  s!"  {p.deed.caller} calls {name}" ++ (if p.deed.value = 0 then "" else s!" with {p.deed.value} wei") ++
    (if p.wait = 0 then "" else s!", {p.wait} seconds later") ++ (if p.told.isEmpty then "" else s!", others answer {", ".intercalate (p.told.toList.map toString)}") ++
    (if p.values.isEmpty then "" else s!": {", ".intercalate (p.values.map toString)}")

register_option hence.refute.seconds : Nat := {defValue := 20, descr := "how long `refute` searches"}
register_option hence.refute.jobs : Nat := {defValue := 2, descr := "how many searches run at the same time"}

unsafe def evalInt (e : Lean.Expr) : MetaM (Story → Int) := do evalExpr (Story → Int) (← mkArrow (.const ``Story []) (.const ``Int [])) e
unsafe def evalTerm (e : Lean.Expr) : MetaM (Story → Lean.Expr) := do
  evalExpr (Story → Lean.Expr) (← mkArrow (.const ``Story []) (.const ``Lean.Expr [])) e

/-- Searches with several seeds at once. The first counterexample ends the others. -/
def hunt (starts : UInt64 → Array Course) (score : Course → Int) (seconds jobs : Nat) : IO (Array Report × Array (Array Course)) := do
  let done ← IO.mkRef false
  let begins := (Array.range jobs).map fun k => starts k.toUInt64
  let tasks ← (Array.range jobs).mapM fun k => IO.asTask (prio := .dedicated) do
    let r ← explore {starts := begins[k]!, callers := people, score := score} k.toUInt64 (1000*seconds) done.get
    if r.line.isSome then done.set true
    return r
  let rs ← tasks.mapM fun t => do IO.ofExcept (← IO.wait t)
  return (rs,begins)

unsafe def refuteUnsafe (name : Name) (ref : Syntax) (statement : Lean.Expr) : MetaM Unit := do
  let .forallE n life body bi := (← whnf statement).cleanupAnnotations | throwErrorAt ref "expected `∀ h : Life p, …`"
  let .app (.const ``Life _) spec := ← whnfR life | throwErrorAt ref "expected `∀ h : Life p, …` and not a statement about {life}"
  let p ← evalExpr Core.Spec (.const ``Core.Spec []) spec
  -- From here on the life is that of a story.
  let guess (α : Lean.Expr) (d : Lean.Expr) (k : Lean.Expr → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `t (.const ``Story []) fun t => withLocalDecl n bi life fun h => do
      mkLambdaFVars #[t] (← mkAppOptM ``Story.guess #[spec,α,t,d,← mkLambdaFVars #[h] (← k t h)])
  let score ← evalInt (← guess (.const ``Int []) (toExpr (0 : Int)) fun t h => broken t (body.instantiate1 h))
  let seconds := hence.refute.seconds.get (← getOptions)
  let begun ← IO.monoMsNow
  let (rs,starts) ← hunt (fun k => ((beginnings p 6).run (0x9E3779B97F4A7C15 * (k+7))).1) (fun x => score x.story) seconds (hence.refute.jobs.get (← getOptions))
  let took := (← IO.monoMsNow) - begun
  let attempts := (rs.map (·.attempts)).sum
  if starts.all (·.isEmpty) then
    logWarningAt ref m!"nothing was tried, because no call of the constructor succeeds"
    return
  let some k := rs.findIdx? (·.line.isSome) |
    logInfoAt ref m!"no counterexample in {took} ms and {attempts} attempts, with {(rs.map (·.kinds)).foldl max 0} kinds of situations. This does not show that the statement is true"
    return
  let some l := rs[k]?.bind (·.line) | return
  let (_,x) := replay {starts := starts[k]!, callers := people, score := fun x => score x.story} l
  let t := x.story
  unless t.good p do throwErrorAt ref "the search found calls that the meaning of the specification does not accept"
  -- The proof: the statement gives this life, and there it is false.
  let story := name ++ `story
  addAndCompile <| .defnDecl {name := story, levelParams := [], type := .const ``Story [], value := toExpr t, hints := .regular 0, safety := .safe}
  let native (e : Lean.Expr) : MetaM Lean.Expr := do
    let g ← mkFreshExprSyntheticOpaqueMVar e
    let rest ← Term.TermElabM.run' <| Tactic.run g.mvarId! <| Tactic.evalTactic (← `(tactic| native_decide))
    unless rest.isEmpty do throwErrorAt ref "the counterexample could not be checked"
    instantiateMVars g
  let good ← mkEq (← mkAppM ``Story.good #[spec,.const story []]) (.const ``Bool.true [])
  let good ← mkAuxTheorem good (← native good)
  let at_ ← mkAppOptM ``Story.life #[spec,mkConst story,good]
  let proof ← withLocalDeclD `all statement fun all => do
    let mut h := mkApp all at_
    let mut e := body.instantiate1 at_
    let mut values := #[]
    repeat
      let e' := e.headBeta
      match e' with
      | .forallE n t b bi =>
        if ← isProp t then
          -- The last part can be decided as a whole. Before it stand premises of further values.
          if (← try some <$> synthInstance (← mkAppM ``Decidable #[e']) catch _ => pure none).isSome then e := e'; break
          h := mkApp h (← mkAuxTheorem t (← native t)); e := b.instantiate1 h
        else
          let value ← evalTerm (← withLocalDeclD `t (.const ``Story []) fun s => do
            let f ← withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← broken s (b.instantiate1 x))
            let best ← mkAppM ``most #[← mkAppOptM ``Tried.tries #[t,none,s],f]
            let quote ← withLocalDeclD `v (← mkAppM ``Prod #[.const ``Int [],t]) fun v => do
              mkLambdaFVars #[v] (← mkAppM ``toExpr #[← mkAppM ``Prod.snd #[v]])
            mkLambdaFVars #[s] (← mkAppM ``Option.getD #[← mkAppM ``Option.map #[quote,best],← mkAppM ``toExpr #[toExpr (0 : Nat)]]))
          let v := value x.story
          values := values.push (n,v)
          h := mkApp h v; e := b.instantiate1 v
      | _ =>
        if let some u ← if (← try some <$> synthInstance (← mkAppM ``Decidable #[e']) catch _ => pure none).isSome then pure none else Meta.unfoldDefinition? e' then e := u
        else e := e'; break
    let no ← mkAppM ``Not #[e]
    let no ← mkAuxTheorem no (← native no)
    return (values,← mkLambdaFVars #[all] (mkApp no h))
  let type ← mkAppM ``Not #[statement]
  addDecl <| .thmDecl {name := name, levelParams := [], type := type, value := ← instantiateMVars proof.2}
  let first := t.args.map toString
  let more := proof.1.toList.map fun ((n,v) : Name × Lean.Expr) => m!", {n} = {v}"
  logInfoAt ref <| m!"refuted in {took} ms and {attempts} attempts: broken by {l.score}{MessageData.joinSep more ""}\n  {t.creator.sender} creates {p.name}({", ".intercalate first})" ++
    (if t.creator.value = 0 then m!"" else m!" with {t.creator.value} wei") ++ m!"\n{"\n".intercalate (x.played.toList.map said)}"

@[implemented_by refuteUnsafe]
opaque refute (name : Name) (ref : Syntax) (statement : Lean.Expr) : MetaM Unit

elab "refute " name:ident " : " t:term : command => Command.liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let e ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  refute ((← getCurrNamespace) ++ name.getId) name (← instantiateMVars e)

end Hence.Core.Refute
