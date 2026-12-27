import Hence.Core.Refute.Command

/-!
Why an induction over the calls fails. A step of it starts in any state that keeps the invariants and the statement, also in one that
no history reaches. `leap` searches such a state and one call after which the statement is false. If a history reaches the state, the
statement is false. If none does, an invariant is missing that excludes it, and the state shows which one.

The statement can speak about the calls so far, for example through a gain. So real calls stand in front, and only the state after
them is chosen freely.
-/
namespace Hence.Core.Refute
open Lean Meta Elab Spec

/-- The state after the calls of the line, with other values in `cells`, and one more call. -/
structure Leap where
  line : Line
  cells : List ((String × List Nat) × Nat)
  last : Move

/-- The tables that a method changes. -/
def written : Body → List String
  | .stop | .ret _ => []
  | .step _ _ s rest => (match s with | .write t .. => [t] | _ => []) ++ written rest
  | .branch _ _ x y rest => written x ++ written y ++ written rest
  | .inline _ _ _ _ x rest => written x ++ written rest

/-- The state keeps the types and all invariants. -/
def keeps (p : Core.Spec) (l : Store) : Bool := match l.commit p true [] with
  | some (some _) => true
  | _ => false

/-- The course, as if its last call had left this state. Token balances come exclusively from replaying the prefix. -/
def Course.moved (x : Course) (l : Store) : Option Course := do
  let h ← x.world.host x.me
  -- Any payments following this call changed the ledger, leaving the stored fields alone.
  let trailing ← x.played.reverse.findIdx? (·.funding.isNone)
  let pos := x.played.size - trailing - 1
  let p ← x.played[pos]?
  let k ← p.records.findIdx? fun (at_,r) => at_ = x.me && r.door matches .enter _
  let (at_,r) ← p.records[k]?
  let .done _ vs logs := r.result | none
  let world : World := x.world.withHost x.me {h with store := l}
  let last : Played := {p with records := p.records.set! k (at_,{r with result := .done l vs logs})}
  return {x with world, played := x.played.set! pos last}

def Leap.state (a : Arena) (y : Leap) : Option (Course × Store) := do
  let (_,x) := replay a y.line
  guard (x.played.size = y.line.moves.size && !x.played.isEmpty)
  let h ← x.world.host x.me
  return (x,compact (y.cells ++ h.store))

/-- The course with the last call, if the state before it keeps everything and the statement is false after it. -/
def Leap.play (a : Arena) (p : Core.Spec) (y : Leap) : Option Course := do
  let (x,l) ← y.state a
  guard (keeps p l)
  let x ← x.moved l
  guard (a.score x ≤ 0)
  let .ok (w,q) := y.last.play x.world | none
  let x := {x with world := w, played := x.played.push q}
  guard (a.score x > 0)
  return x

section
variable (s : Setup) (p : Core.Spec)

/-- Another value for a field. -/
def other (x : Course) (ty : Ty) (l : Store) (old : Nat) : Rand Nat := do
  match ty with
  | .address => among (#[0,x.me] ++ s.arena.callers) 1
  | .bool => return 1 - min old 1
  | _ =>
    let near := (l.map (·.2)).toArray
    match ← below 8 with
    | 0 => return 0
    | 1 => return 1 + (← below 3)
    | 2 => return old + 1
    | 3 => return old - 1
    | 4 => return 2*old + (← below 2)
    | 5 => return x.world.time + (← below 3) - 1
    | 6 => return 10 ^ (← below 20)
    | _ => among near 1

/-- Some fields with other values. Often two of them change by the same amount, as an entry and the sum over all entries do. -/
def chosen (x : Course) (l : Store) : Rand (List ((String × List Nat) × Nat)) := do
  let names := (p.methods.flatMap fun m => written m.body) ++ (p.receive.map (written ·.body)).getD []
  let tables := (p.tables.filter fun t => names.contains t.name).toArray
  if tables.isEmpty then return []
  let cell : Rand ((String × List Nat) × Ty) := do
    let some t := tables[← below tables.size]? | return (("",[]),.uint)
    let ks ← t.keys.mapM fun k => match k with
      | .address => among s.arena.callers 1
      | .bool => below 2
      | .index n => below n
      | _ => below 3
    let there := l.filterMap fun ((f,ks),_) => if f = t.name then some ks else none
    let old ← among there.toArray ks
    return ((t.name,if !t.keys.isEmpty && (← chance 40) then old else ks),t.value)
  let mut out := []
  let count ← below 3
  for _ in [0:count+1] do
    let now := out ++ l
    let (c,ty) ← cell
    let old := Store.state now c.1 c.2
    let new ← other s x ty now old
    out := (c,new) :: out
    if ← chance 50 then
      let (d,ty') ← cell
      if d != c && !(ty' matches .address | .bool) then
        let old' := Store.state now d.1 d.2
        out := (d,if old ≤ new then old' + (new - old) else old' - (old - new)) :: out
  return out

def leapOnce : Rand (Option Leap) := do
  let begin_ ← below s.arena.starts.size
  let some first := s.arena.starts[begin_]? | return none
  let mut x := first
  let mut moves := #[]
  let want ← below 3
  for _ in [0:8] do
    if moves.size > want then break
    if let some (m,x') ← next s x then x := x'; moves := moves ++ m
  if moves.isEmpty then return none
  let some h := x.world.host x.me | return none
  let line : Line := {start := begin_, moves}
  for _ in [0:12] do
    let cells ← chosen s p x h.store
    let l := compact (cells ++ h.store)
    unless keeps p l do continue
    let some x' := x.moved l | return none
    if s.arena.score x' > 0 then continue
    for _ in [0:8] do
      if let some (_,z) ← next s x' then
        if s.arena.score z > 0 then
          let some m := (literal z).back? | continue
          let y : Leap := {line := {line with moves := literal x}, cells, last := m}
          if (y.play s.arena p).isSome then return some y
  return none
end

/-- How much there is to read. A history without a chosen state comes first. -/
def Leap.size (y : Leap) : Nat :=
  let digits (n : Nat) := (toString n).length
  let move (m : Move) := 4 + (m.args.push m.value |>.map fun | .lit n => digits n | _ => 9).sum
  (y.cells.map fun (_,n) => 40 + digits n).sum + (y.line.moves.map move).sum + move y.last

/-- Less that differs from the real state, fewer calls and smaller numbers. -/
def Leap.short (a : Arena) (p : Core.Spec) (y : Leap) : Leap := Id.run do
  let mut y := y
  let ok (z : Leap) : Bool := (z.play a p).isSome
  for _ in [0:4] do
    let was := (y.cells,y.line.moves,y.last)
    for i in [0:y.cells.length] do
      let k := y.cells.length-1-i
      let z := {y with cells := y.cells.eraseIdx k}
      if ok z then y := z
    for i in [0:y.cells.length] do for j in [0:i] do
      let z := {y with cells := (y.cells.eraseIdx i).eraseIdx j}
      if i < y.cells.length && ok z then y := z
    for i in [0:y.line.moves.size] do
      let z := {y with line := {y.line with moves := y.line.moves.eraseIdxIfInBounds (y.line.moves.size-1-i)}}
      if ok z then y := z
    -- All amounts in the calls together. The chosen fields keep their difference from the real ones.
    for g in together do
      let less (m : Move) : Move := {m with value := (match m.value with | .lit n => .lit (g n) | v => v), args := m.args.map fun | .lit n => if n < 1000 then .lit n else .lit (g n) | v => v}
      let line := {y.line with moves := y.line.moves.map less}
      let real (l : Line) (c : String × List Nat) : Nat := match (replay a l).2.world.host place with | some h => h.store.state c.1 c.2 | none => 0
      let cells := y.cells.map fun (c,v) =>
        let (was,now) := (real y.line c,real line c)
        (c,if was ≤ v then now + (v - was) else now - (was - v))
      let z : Leap := {line, cells, last := less y.last}
      if z.size < y.size && ok z then y := z
    -- Each number alone, then all that are equal, then all cells by the same difference.
    for i in [0:y.cells.length] do
      let some (c,n) := y.cells[i]? | continue
      for m in simpler n do
        if m ≥ n then continue
        let z := {y with cells := y.cells.set i (c,m)}
        if ok z then y := z; break
        let z := {y with cells := y.cells.map fun (d,k) => (d,if k = n then m else k)}
        if ok z then y := z; break
        let z := {y with cells := y.cells.map fun (d,k) => (d,k-(n-m))}
        if ok z then y := z; break
    let tuned (m : Move) (put : Move → Leap) (y : Leap) : Leap := Id.run do
      let mut y := y
      let mut m := m
      for i in [0:m.args.size] do
        if let some (.lit n) := m.args[i]? then for v in simpler n do
          if v ≥ n then continue
          let m' := {m with args := m.args.set! i (.lit v)}
          if ok (put m') then y := put m'; m := m'; break
      if let .lit n := m.value then for v in simpler n do
        if v ≥ n then continue
        let m' := {m with value := .lit v}
        if ok (put m') then y := put m'; m := m'; break
      return y
    y := tuned y.last (fun m => {y with last := m}) y
    for i in [0:y.line.moves.size] do
      let some m := y.line.moves[i]? | continue
      y := tuned m (fun m => {y with line := {y.line with moves := y.line.moves.set! i m}}) y
    if was == (y.cells,y.line.moves,y.last) then break
  return y

/-- What breaks a step of the induction. -/
structure Stuck where
  /-- The method of the last call. -/
  method : String
  /-- No field was changed, so the calls are a history that breaks the statement. -/
  reached : Bool
  text : String
  /-- These calls. The last one begins in the state that was chosen. -/
  story : Story
  payments : List (Nat × Funding)

unsafe def leapUnsafe (statement : Lean.Expr) (seconds : Nat) : MetaM (Option Stuck) := do
  let some a ← asked? statement | return none
  unless a.scope == .life do return none
  let ps ← a.contracts
  let p := (ps.head?.map (·.2)).getD default
  let score ← evalData Int (← a.guess fun t h => broken t (a.body.instantiate1 h)) (.const ``Int [])
  let arena : Arena := {starts := (beginnings p 10).from 0x9E3779B97F4A7C15, callers := people, score := fun x => score (.story x.story)}
  if arena.starts.isEmpty then return none
  let s := arena.setup
  let begun ← IO.monoMsNow
  let mut found : Option (Nat × Leap) := none
  let mut dice : Dice := {bits := 12345}
  let mut stop := begun + 1000*seconds
  -- After the first find it goes on for a moment and keeps the simplest one.
  while (← IO.monoMsNow) < stop do
    let (r,d) := (leapOnce s p).run dice
    dice := d
    if let some y := r then
      let y := y.short arena p
      if found.isNone then stop := min stop ((← IO.monoMsNow) + 1500)
      if found.all (y.size < ·.1) then found := some (y.size,y)
  let some (_,y) := found | return none
  let some x := y.play arena p | return none
  let some (before,l) := y.state arena | return none
  let some real := before.world.host before.me | return none
  let t := x.story
  let some last := t.entries.getLast? | return none
  -- The last call is a run of the specification from the chosen state.
  unless last.good p t.creator.self l do return none
  let ns := t.names p []
  let (claim,sides,_) ← withLocalDeclD `h a.life fun h => a.claim (.story t) (a.body.instantiate1 h) #[] h
  let told := t.told p ns
  let line (c : Told) := s!"{c.who} calls {c.method}({", ".intercalate (c.args.map fun (n,v) => if n.isEmpty then v else s!"{n} = {v}")})" ++
    (if c.value = 0 then "" else s!" with {c.value} wei") ++ if c.results.isEmpty then "" else s!" and gets {", ".intercalate (c.results.map toString)}"
  let field : (String × List Nat) × Nat → String := fun ((f,ks),v) =>
    let table := p.tables.find? (·.name == f)
    let show_ (ty : Option Ty) (n : Nat) := if ty == some .address then (if n = 0 then "nobody" else ns.of n) else if ty == some .bool then (if n = 0 then "false" else "true") else toString n
    let keys := ks.zipIdx.map fun (k,i) => show_ (table.bind (·.keys[i]?)) k
    f ++ (if ks.isEmpty then "" else s!"[{", ".intercalate keys}]") ++ " = " ++ show_ (table.map (·.value)) v
  let reached := y.cells.isEmpty
  let calls := told.drop 1
  let mut out := #[s!"  {(told.head?.map (·.who)).getD ""} creates {p.name}({", ".intercalate ((told.head?.map (·.args)).getD [] |>.map fun (n,v) => s!"{n} = {v}")})"]
  for (c,i) in calls.dropLast.zipIdx 1 do out := out.push s!"  {i}. {line c}"
  for (pos,tx) in x.payments do out := out.push (tx.line ns pos).describe
  unless reached do
    out := out.push "  suppose that the state is now another one, which keeps all invariants and the statement:"
    for ((f,ks),v) in y.cells do
      out := out.push s!"    {field ((f,ks),v)}, and not {((field ((f,ks),real.store.state f ks)).splitOn " = ").getLast!}"
    let rest := l.filter fun (c,_) => !y.cells.any (·.1 == c)
    unless rest.isEmpty do out := out.push s!"    the rest as it is: {", ".intercalate (rest.reverse.map field)}"
  if let some c := calls.getLast? then out := out.push s!"  {calls.length}. {line c}"
  out := out.push <| s!"  then this is false: {claim}" ++ match sides with | some (u,v) => s!", the left side is {u} and the right side {v}" | none => ""
  out := out.push <| if reached then "  These calls should be a history that breaks the statement, but Lean has not checked it."
    else "  If calls can lead to such a state, the statement is false. If not, an invariant is missing that excludes it."
  return some ⟨((calls.getLast?.map (·.method)).getD ""),reached,"\n".intercalate out.toList,t,x.payments⟩

/-- A state that keeps all invariants and the statement, and a call after which the statement is false. `none` if nothing was found in
this time, or if the statement has a form that the search does not know. -/
@[implemented_by leapUnsafe]
opaque leap (statement : Lean.Expr) (seconds : Nat) : MetaM (Option Stuck)

/-- `why_not statement` shows what breaks a step of an induction over the calls. -/
elab "why_not " t:term : command => Command.liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let e ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  match ← leap (← instantiateMVars e) 5 with
  | some x => logInfoAt t m!"{x.method} breaks the step\n{x.text}"
  | none => logInfoAt t "no state was found from which one call breaks the statement"

end Hence.Core.Refute
