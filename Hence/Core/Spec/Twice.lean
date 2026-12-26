import Hence.Core.Spec.Syntax

/-!
An assignment excludes every other change of the same place. This check finds two changes that
certainly meet on one way through a method, so that the reader can name both lines. If it depends on
the keys or on the conditions whether they meet, the proof decides.
-/
namespace Hence.Core.Spec.Twice

/-- A change on the way so far. Equal `keys` have equal values. `under` are the arms around it. -/
structure Row where
  table : String
  keys : List Expr
  sets : Bool
  line : Nat
  under : List (Nat × Bool)
  deriving BEq

structure Way where
  rows : List Row := []
  /-- Another number after each call that stores the changes, because reads see them from then on. -/
  era : Nat := 0

/-- Two changes that exclude each other, the earlier line first. -/
structure Clash where
  table : String
  keyed : Bool
  first : Nat
  second : Nat

/-- The state is the next unused number. -/
abbrev M := StateT Nat (Except Clash)

def fresh : M Nat := modifyGet fun n => (n,n+1)

mutual
/-- An expression over the values at entry and unknown numbers. -/
def value (env : List Expr) (era : Nat) : Expr → Expr
  | .var i => env[i]?.getD (.var i)
  | .read t ks => .read s!"{t}@{era}" (values env era ks)
  | .op o x y => .op o (value env era x) (value env era y)
  | .ite c x y => .ite (value env era c) (value env era x) (value env era y)
  | e => e
def values (env : List Expr) (era : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => value env era e :: values env era es
end

/-- What a name stands for. A computed value becomes an unknown number, so that expressions stay small. -/
def named (env : List Expr) (era : Nat) (e : Expr) : M Expr := do
  let leaf : Expr → Bool | .lit _ | .var _ | .ctx _ => true | _ => false
  let v := value env era e
  if leaf v || (match v with | .read _ ks => ks.all leaf | _ => false) then return v
  return .var (← fresh)

/-- If one arm list contains the other, every way through one change goes through the other too. -/
def Way.add (w : Way) (r : Row) : M Way := do
  if let some e := w.rows.find? fun e => e.table == r.table && e.keys == r.keys && (e.sets || r.sets) &&
      (e.under.all r.under.contains || r.under.all e.under.contains) then
    throw ⟨r.table,!r.keys.isEmpty,e.line,r.line⟩
  return {w with rows := r :: w.rows}

/-- Two ways meet again. `none` is a way that ended before. -/
def join (id : Nat) : Option Way → Option Way → M (Option Way)
  | none, none => return none
  | some w, none | none, some w =>
    return some {w with rows := w.rows.map fun r => {r with under := r.under.filter (·.1 != id)}}
  | some x, some y => do
    let only (w other : Way) (arm : Bool) := (w.rows.filter (!other.rows.contains ·)).map fun r =>
      if r.under.contains (id,arm) then r else {r with under := r.under ++ [(id,arm)]}
    let (a,b) := (only x y true,only y x false)
    let out (r : Row) := r.under.filter (·.1 != id)
    -- A place that changes in both arms changes on every way.
    let both := a.flatMap fun r => (b.filter fun s => r.table == s.table && r.keys == s.keys && out r == out s).map
      fun s => {r with sets := r.sets && s.sets, under := out r}
    let next ← fresh
    return some ⟨x.rows.filter y.rows.contains ++ a ++ b ++ both,if x.era == y.era then x.era else next⟩

/-- The results are new values. -/
def step (env : List Expr) (under : List (Nat × Bool)) (line : Nat) (w : Way) : Step → M (List Expr × Way)
  | .bind e => return ([← named env w.era e],w)
  | .choose .. | .create .. => return ([.var (← fresh)],w)
  | .write table keys change => return ([],← w.add ⟨table,values env w.era keys,change matches .set _,line,under⟩)
  | .call _ sig _ _ _ during _ => do
    let rs ← sig.outputs.mapM fun _ => return .var (← fresh)
    return (rs,← behind during)
  | .send _ _ _ during _ => return ([],← behind during)
  | .require .. | .emit .. => return ([],w)
where
  /-- If methods stay open, the changes made so far are stored, and the next ones count from there. -/
  behind (during : List String) : M Way := do
    let next ← fresh
    return if during.isEmpty then w else {era := next}

/-- The way behind the end of a block, and the one behind its `return` with the number of results. -/
def walk (env : List Expr) (under : List (Nat × Bool)) : Body → Way → M (Option Way × Option (Way × Nat))
  | .stop, w => return (some w,none)
  | .ret es, w => return (none,some (w,es.length))
  | .step line _ s rest, w => do
    let (vs,w) ← step env under line w s
    walk (env ++ vs) under rest w
  | .branch _ _ yes no rest, w => do
    let id ← fresh
    let (a,x) ← walk env (under ++ [(id,true)]) yes w
    let (b,y) ← walk env (under ++ [(id,false)]) no w
    let early ← meet id x y
    let some w ← join id a b | return (none,early)
    let (c,late) ← walk env under rest w
    return (c,← meet (← fresh) early late)
  | .inline _ _ _ args body rest, w => do
    let vs ← args.mapM (named env w.era)
    let (a,x) ← walk vs under body w
    let some w ← join (← fresh) a (x.map (·.1)) | return (none,none)
    let rs ← (List.range ((x.map (·.2)).getD 0)).mapM fun _ => return .var (← fresh)
    walk (env ++ rs) under rest w
where
  meet (id : Nat) (x y : Option (Way × Nat)) : M (Option (Way × Nat)) := do
    return (← join id (x.map (·.1)) (y.map (·.1))).map (·,((x <|> y).map (·.2)).getD 0)

/-- `count` values are known at the start of the block. -/
def find (count : Nat) (b : Body) : Option Clash :=
  match (walk ((List.range count).map .var) [] b {}).run count with
  | .error c => some c
  | .ok _ => none

def Clash.print (c : Clash) (method : String) : String :=
  let what := if c.keyed then s!"{c.table} for the same key" else c.table
  (if c.first == c.second then s!"line {c.second}: this line changes {what} twice on one way through {method}. "
    else s!"line {c.second}: {method} changes {what} twice on one way, here and in line {c.first}. ") ++
  "All changes happen together at the end, so an assignment excludes any other change"

end Hence.Core.Spec.Twice
