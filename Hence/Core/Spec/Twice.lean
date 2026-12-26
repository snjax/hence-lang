import Hence.Core.Spec.Check

/-!
All changes of a method happen together at its end. Two checks follow the ways through a method, so
that the reader can name both lines of a mistake.

An assignment excludes every other change of the same place. Here two changes have to meet for certain.
If it depends on the keys or on the conditions whether they meet, the proof decides.

A line below a change still sees the old value. So a method may not read a place that a line above it
could have changed, and it means the same from top to bottom and all at once.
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

/-- Two changes that exclude each other, the earlier line first. With `reads` the second line only reads the place.
Then it is `none` behind `return`, which has no line of its own. -/
structure Clash where
  table : String
  keyed : Bool
  first : Nat
  second : Option Nat
  reads : Bool := false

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
    throw ⟨r.table,!r.keys.isEmpty,e.line,some r.line,false⟩
  return {w with rows := r :: w.rows}

/-- Two written keys that differ belong to different places, and nothing else is certain. -/
def apart : Expr → Expr → Bool
  | .lit a, .lit b => a != b
  | _, _ => false

mutual
/-- The first change above that a place in this expression could belong to. -/
def Way.old (w : Way) (env : List Expr) (line : Option Nat) : Expr → Option Clash
  | .read t ks => match w.olds env line ks with
    | some c => some c
    | none => (w.rows.reverse.find? fun r => r.table == t && !((r.keys.zip (values env w.era ks)).any fun (a,b) => apart a b)).map
        fun r => ⟨t,!ks.isEmpty,r.line,line,true⟩
  | .op _ x y => w.old env line x <|> w.old env line y
  | .ite c x y => w.old env line c <|> w.old env line x <|> w.old env line y
  | _ => none
def Way.olds (w : Way) (env : List Expr) (line : Option Nat) : List Expr → Option Clash
  | [] => none
  | e :: es => w.old env line e <|> w.olds env line es
end

def Way.look (w : Way) (env : List Expr) (line : Option Nat) (es : List Expr) : M Unit :=
  match w.olds env line es with
  | some c => throw c
  | none => return

def told : Reason → List Expr
  | .error _ es => es
  | _ => []

/-- Everything that a step reads. `+=` and `-=` need no value of their own field. -/
def seen : Step → List Expr
  | .bind e | .choose _ e => [e]
  | .require e why => e :: told why
  | .write _ keys change => keys ++ match change with | .set e | .add e | .sub e => [e] | .solve _ => []
  | .emit _ es => es
  | .call target _ es value _ _ why => target :: value :: es ++ told why
  | .send target value _ _ why => target :: value :: told why
  | .create _ _ es value why => value :: es ++ told why

mutual
/-- Whether the value of variable `i` occurs in an expression. -/
def within (i : Nat) : Expr → Bool
  | .var j => i == j
  | .read _ ks => among i ks
  | .op _ x y => within i x || within i y
  | .ite c x y => within i c || within i x || within i y
  | .lit _ | .ctx _ => false
def among (i : Nat) : List Expr → Bool
  | [] => false
  | e :: es => within i e || among i es
end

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
  | .ret es, w => do
    w.look env none es
    return (none,some (w,es.length))
  | .step line _ s rest, w => do
    w.look env line (seen s)
    let (vs,w) ← step env under line w s
    walk (env ++ vs) under rest w
  | .branch line test yes no rest, w => do
    w.look env line [test]
    let id ← fresh
    let (a,x) ← walk env (under ++ [(id,true)]) yes w
    let (b,y) ← walk env (under ++ [(id,false)]) no w
    let early ← meet id x y
    let some w ← join id a b | return (none,early)
    let (c,late) ← walk env under rest w
    return (c,← meet (← fresh) early late)
  | .inline line _ _ args body rest, w => do
    w.look env line args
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
  let line := (c.second.map fun n => s!"line {n}: ").getD ""
  if c.reads then
    let what := if c.keyed then s!"{c.table} for a key that can be the same" else c.table
    s!"{line}{if c.second.isSome then "this line" else s!"the return of {method}"} reads {c.table}, but \
      {if c.second == some c.first then "it" else s!"line {c.first}"} has already changed {what}. All changes happen together at the end, \
      so this would be the old value. Read it before that change, or name the new value, as in let after = x + n"
  else
  let what := if c.keyed then s!"{c.table} for the same key" else c.table
  (if c.second == some c.first then s!"{line}this line changes {what} twice on one way through {method}. "
    else s!"{line}{method} changes {what} twice on one way, here and in line {c.first}. ") ++
  "All changes happen together at the end, so an assignment excludes any other change"

/-- Whether a block uses variable `i`. The body of a transition sees only its arguments. -/
def used (i : Nat) : Body → Bool
  | .stop => false
  | .ret es => among i es
  | .step _ _ s rest => among i (seen s) || used i rest
  | .branch _ test yes no rest => within i test || used i yes || used i no || used i rest
  | .inline _ _ _ args _ rest => among i args || used i rest

/-- A name of a `let` with its line, whether the line has an effect without it, and whether a later line uses it. -/
structure Named where
  line : Nat
  name : String
  effect : Bool
  used : Bool

/-- The names in a block that starts with `n` variables. Each member of a family `x` counts as `x`. -/
def names (n : Nat) : Body → List Named
  | .stop | .ret _ => []
  | .step line xs s rest => row line xs (s matches .call .. | .create ..) rest ++ names (n + s.width) rest
  | .branch _ _ yes no rest => names n yes ++ names n no ++ names n rest
  | .inline line _ xs args body rest => row line xs true rest ++ names args.length body ++ names (n + body.width) rest
where
  row (line : Nat) (xs : List String) (effect : Bool) (rest : Body) : List Named :=
    xs.zipIdx.map fun (x,k) => ⟨line,(x.takeWhile (· != '[')).toString,effect,used (n+k) rest⟩

/-- A `let` that nobody uses is a mistake, or it hides a condition: `let left = a - b` reverts where `b` is greater. -/
def idle (count : Nat) (b : Body) : Option String := do
  let all := names count b
  let x ← all.find? fun x => x.name != "_" && all.all fun y => y.line != x.line || y.name != x.name || !y.used
  return s!"line {x.line}: nobody uses {x.name}. {if x.effect then "Write _ in its place"
    else "Remove this line, or write a require if it is a condition"}"

end Hence.Core.Spec.Twice
