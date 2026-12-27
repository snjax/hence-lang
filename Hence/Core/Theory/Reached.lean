import Hence.Core.Theory.Asks
import Hence.Core.Theory.Import
import Hence.Core.Theory.Together
import Hence.Core.Spec.Reverts

/-!
# Who can call whom in a common history

A history of several contracts has no call that comes in while one of them waits, see `Spec.Turns`. A lock gives that. Without one it is a
condition, unless the sources show that nobody whom the contract asks can call it back. -/

namespace Hence.Core.Theory
open Lean Meta

/-- A contract of a common history, by its name in it. -/
structure Member where
  name : Name
  spec : Name
  source : Core.Spec

/-- The premise `h.i.start.field = h.j.me`: this field of `i` holds the address of `j`. -/
structure Link where
  holder : Name
  field : String
  to : Name

mutual
/-- Pays somebody or creates a contract. Whom this lets act, no request says. -/
def paysOrCreates : Spec.Body → Bool
  | .stop | .ret _ => false
  | .step _ _ s rest => pays s || paysOrCreates rest
  | .branch _ _ yes no rest => paysOrCreates yes || paysOrCreates no || paysOrCreates rest
  | .inline _ _ _ _ body rest => paysOrCreates body || paysOrCreates rest
def pays : Spec.Step → Bool
  | .send .. | .create .. => true
  | .bind _ | .choose .. | .require .. | .write .. | .emit .. | .call .. => false
end

section
variable (members : List Member) (links : List Link)

def bodies (p : Core.Spec) : List Spec.Method := p.methods ++ p.receive.toList

/-- Whom this request goes to, if its target is a field that no method changes and a premise says who stands there. -/
def goal (m : Member) (a : Spec.Ask) : Option Name :=
  match a.target with
  | .read field [] =>
    if (bodies m.source).any fun x => x.body.writes.any (·.1 == field) then none
    else (links.find? fun l => l.holder == m.name && l.field == field).map (·.to)
  | _ => none

/-- The methods of `k` that this request of `m` can call. -/
def answering (m : Member) (a : Spec.Ask) (k : Member) : List Spec.Method :=
  if (goal links m a).all (· == k.name) then k.source.methods.filter fun x => EVM.methodID x.canonical == EVM.methodID a.sig.canonical else []

/-- Everybody whom one of `found` can make act, over the contracts of the history. -/
def reached : Nat → List Member → List Member
  | 0, found => found
  | n+1, found =>
    let more := members.filter fun k => !(found.any (·.name == k.name)) && found.any fun m =>
      (Spec.asks m.source).any (fun a => !(answering links m a k).isEmpty) || Spec.pays m.source && k.source.receive.isSome
    reached n (found ++ more)

/-- Everything that the contract asks goes to contracts of the history, and so does everything that these ask, and none of them asks it. -/
def neverBack (m : Member) : Bool :=
  let closed := fun (k : Member) => !((bodies k.source).any (paysOrCreates ·.body)) && (Spec.asks k.source).all fun a => (goal links k a).isSome
  let asked := members.filter fun k => (Spec.asks m.source).any fun a => goal links m a == some k.name
  let all := reached members links members.length asked
  closed m && all.all fun k => closed k && k.name != m.name && (Spec.asks k.source).all fun a => goal links k a != some m.name

/-- The requests of `m` during which another contract of the history can call it back: the method, the line, whom it asks for what, and who
calls which method of `m` then. -/
def callsBack (m : Member) : List Json := ((bodies m.source).flatMap fun x => x.body.requests.flatMap fun a =>
  (members.filter fun k => k.name != m.name && !(answering links m a k).isEmpty).flatMap fun k =>
    -- What `m` itself does then is not the point, so nobody is reached through it.
    (reached (members.filter (·.name != m.name)) links members.length [k]).flatMap fun back => (Spec.asks back.source).flatMap fun b =>
      ((answering links back b m).filter fun y => a.during.contains y.name).map fun y =>
        Json.mkObj [("within",x.name),("line",a.line),("method",a.sig.name),("asked",toString k.spec),("by",toString back.spec),("into",y.name)]).eraseDups
end

/-- The source of one member. Here nothing knows that a definition by cases is one, so it is unfolded like every other, down to the source. -/
partial def sourceOf (e : Lean.Expr) (word : String := "spec") : MetaM (Option Name) := do
  let e ← whnfCore e
  if let .const n@(.str _ last) _ := e then if last == word then return some n
  match ← unfoldDefinition? e with
  | some e' => sourceOf e' word
  | none => return none

/-- Unfolds `e` until it begins with `name`. -/
partial def headed (name : Name) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e ← whnfCore e
  if e.isAppOf name then return some e
  match ← unfoldDefinition? e with
  | some e' => headed name e'
  | none => return none

/-- The contracts of the common histories in this statement, and what its premises say about their fields. Only premises that stand in the
statement itself count. -/
def gathered (sources : List (Name × Core.Spec)) (statement : Lean.Expr) : MetaM (Option (List Member × List Link)) :=
  forallTelescope statement fun xs _ => do
    let mut histories := #[]
    for x in xs do
      if (← whnfR (← inferType x)).isAppOf ``Spec.Together then histories := histories.push x
    let #[h] := histories | return none
    let given := (← whnfR (← inferType h)).getAppArgs
    let some index := given[0]? | return none
    let some specs := given[2]? | return none
    let .const who _ := index | return none
    let some (.inductInfo info) := (← getEnv).find? who | return none
    let mut members := #[]
    for c in info.ctors do
      let some spec ← sourceOf (mkApp specs (.const c [])) | return none
      let some source := sources.lookup spec | return none
      members := members.push {name := c, spec, source}
    let life := fun (e : Lean.Expr) => do
      let some e ← headed ``Spec.Together.life e | return none
      unless e.getAppArgs.contains h do return none
      let .const i _ ← whnfR e.appArg! | return none
      return some i
    let mut links := #[]
    for x in xs do
      let some (_,a,b) := (← whnfR (← inferType x)).eq? | continue
      for (a,b) in [(a,b),(b,a)] do
        let .const f _ := a.getAppFn | continue
        unless a.getAppNumArgs == 1 do continue
        let some state ← headed ``Spec.Life.start a.appArg! | continue
        let some me ← headed ``Spec.Life.me b | continue
        let (some i,some j) := (← life state.appArg!,← life me.appArg!) | continue
        let some m := members.find? (·.name == i) | continue
        for t in m.source.tables do
          if t.keys.isEmpty && f == m.spec.getPrefix ++ `State ++ fieldName t.name then links := links.push {holder := i, field := t.name, to := j}
    return some (members.toList,links.toList)

end Hence.Core.Theory
