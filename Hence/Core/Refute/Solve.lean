import Hence.Core.Refute.Search

/-!
Amounts for a fixed order of calls. The runner follows a recorded history again, this time with a term for every number, and
notes what has to hold so that everything happens as before: each condition, choice and invariant. How the statement
depends on the numbers is measured: one number of the history is changed at a time. Z3 then looks for amounts that break
it. Nothing here is trusted, since the search plays the calls with the new amounts, and the proof checks them.

What tokens answer, the times and the ether of the contract stay as they were. Other answers, such as a price, are unknown too.
-/
namespace Hence.Core.Refute
open Spec

/-- A number and a term for it. Without a term it is fixed. -/
structure Sym where
  v : Nat
  t : Option String := none
  deriving Inhabited

def Sym.text (x : Sym) : String := x.t.getD (toString x.v)

inductive Note where
  | make (s : String)
  | fact (s : String)
  deriving Inhabited

def Note.text : Note → String | .make s => s | .fact s => s!"(assert {s})"

structure Notes where
  lines : Array Note := #[]
  fresh : Nat := 0
  deriving Inhabited

abbrev Follow := StateT Notes (Except String)

def need (s : String) : Follow Unit := modify fun n => {n with lines := n.lines.push (.fact s)}
def name (v : Nat) (s : String) : Follow Sym := do
  let k := (← get).fresh
  modify fun n => {n with fresh := k+1, lines := n.lines.push (.make s!"(define-fun t{k} () Int {s})")}
  return ⟨v,some s!"t{k}"⟩
def unknown (v : Nat) : Follow Sym := do
  let k := (← get).fresh
  modify fun n => {n with fresh := k+1, lines := n.lines.push (.make s!"(declare-const t{k} Int)(assert (<= 0 t{k}))")}
  return ⟨v,some s!"t{k}"⟩
/-- The number stays what it is. -/
def pin (x : Sym) : Follow Nat := do
  if let some t := x.t then need s!"(= {t} {x.v})"
  return x.v

abbrev Shadow := List ((String × List Nat) × Sym)
def Shadow.read (l : Shadow) (t : String) (ks : List Nat) : Sym := (l.lookup (t,ks)).getD ⟨0,none⟩

/-- What `x` needs is needed only under this condition. `none` if it has no value with the numbers as they are. -/
def under {α} (cond : String) (x : Follow α) : Follow (Option α) := do
  let n ← get
  match x.run n with
  | .error _ => return none
  | .ok (v,n') =>
    let more := (n'.lines.extract n.lines.size n'.lines.size).map fun | .fact s => .fact s!"(=> {cond} {s})" | m => m
    set {n' with lines := n.lines ++ more}
    return some v

mutual
partial def follow (l : Shadow) (c : Ctx) (paid : Sym) (env : List Sym) : Expr → Follow Sym
  | .lit n => return ⟨n,none⟩
  | .var i => match env[i]? with | some x => return x | none => throw "a variable"
  | .ctx .value => return paid
  | .ctx a => return ⟨c.get a,none⟩
  | .read t ks => return l.read t (← keysOf l c paid env ks)
  | .ite p x y => do
    let q ← follow l c paid env p
    let taken : Follow Sym := do if (← pin q) = 0 then follow l c paid env y else follow l c paid env x
    if q.t.isNone then return ← taken
    -- It can come out differently with other amounts, so both sides count.
    let before ← get
    let some a ← under s!"(not (= {q.text} 0))" (follow l c paid env x) | taken
    let some b ← under s!"(= {q.text} 0)" (follow l c paid env y) | do set before; taken
    if a.t.isNone && b.t.isNone && a.v = b.v then return a
    name (if q.v = 0 then b.v else a.v) s!"(ite (= {q.text} 0) {b.text} {a.text})"
  | .op o x y => do
    let a ← follow l c paid env x
    let b ← follow l c paid env y
    let some v := o.apply a.v b.v | throw "an undefined value"
    let fixed := a.t.isNone && b.t.isNone
    match o with
    | .eq | .lt | .le =>
      if fixed then return ⟨v,none⟩
      name v s!"(ite ({match o with | .eq => "=" | .lt => "<" | _ => "<="} {a.text} {b.text}) 1 0)"
    | _ =>
      if fixed then return ⟨v,none⟩
      match o with
      | .add => name v s!"(+ {a.text} {b.text})"
      | .sub => need s!"(<= {b.text} {a.text})"; name v s!"(- {a.text} {b.text})"
      | .mul => name v s!"(* {a.text} {b.text})"
      | .div | .mod =>
        let q ← unknown (a.v / b.v)
        need s!"(< 0 {b.text})"
        need s!"(<= (* {q.text} {b.text}) {a.text})"
        need s!"(< {a.text} (+ (* {q.text} {b.text}) {b.text}))"
        if o matches .div then return q else name v s!"(- {a.text} (* {q.text} {b.text}))"
      | _ =>
        let k ← pin b
        if k = 0 then return ⟨1,none⟩
        if k > 6 then return ⟨v,(← (do discard <| pin a; return none : Follow (Option String)))⟩
        name v ((List.range (k-1)).foldl (fun s _ => s!"(* {a.text} {s})") a.text)
partial def keysOf (l : Shadow) (c : Ctx) (paid : Sym) (env : List Sym) (ks : List Expr) : Follow (List Nat) :=
  ks.mapM fun k => do pin (← follow l c paid env k)
end

inductive Turn where
  | set (x : Sym) | add (x : Sym) | sub (x : Sym) | solve

structure Seat' where
  store : Shadow
  env : List Sym := []
  updates : List ((String × List Nat) × Turn) := []

/-- What the run of one method has recorded and not used yet, and the terms of the calls to others. -/
structure Tape where
  choices : List (Option Nat)
  calls : List Heard
  after : Store
  sent : Array (Array Sym) := #[]
  /-- Answers that can be chosen, by the call and the place in it. -/
  told : Array (Nat × Nat × Sym) := #[]
  /-- This call has failed so far, so nothing is recorded. These are the answers of others. -/
  tried : Option (List Nat) := none
  /-- The condition that stopped it. Nothing behind it counts. -/
  stopped : Bool := false

abbrev Reel := StateT Tape Follow

def bounded (b : Option Nat) (x : Sym) : Follow Unit := do
  if let (some b,some t) := (b,x.t) then need s!"(< {t} {b})"

/-- The new state. The amounts that the invariants determine are unknown, and the invariants are conditions. -/
def settle (p : Core.Spec) (first : Bool) (after : Store) (l : Shadow) (us : List ((String × List Nat) × Turn)) : Follow Shadow := do
  if us.isEmpty && !first then return l
  let none_ : Ctx := ⟨0,0,0,0,0⟩
  let mut out := l
  for k in (us.map (·.1)).eraseDups do
    let mine := us.filter (·.1 == k) |>.map (·.2)
    let mut x := l.read k.1 k.2
    if mine.any (· matches .solve) then x ← unknown (after.state k.1 k.2)
    else
      if let some y := mine.findSome? fun | .set y => some y | _ => none then x := y
      for u in mine do if let .add y := u then x ← if x.t.isNone && y.t.isNone then pure ⟨x.v+y.v,none⟩ else name (x.v+y.v) s!"(+ {x.text} {y.text})"
      for u in mine do if let .sub y := u then
        if x.t.isSome || y.t.isSome then need s!"(<= {y.text} {x.text})"
        x ← if x.t.isNone && y.t.isNone then pure ⟨x.v-y.v,none⟩ else name (x.v-y.v) s!"(- {x.text} {y.text})"
    if let some t := p.tables.find? (·.name == k.1) then bounded t.value.bound x
    out := (k,x) :: out.filter (·.1 != k)
  let marks := (out.flatMap (·.1.2) ++ out.filterMap fun (_,x) => if x.t.isNone then some x.v else none).eraseDups
  let tuples := fun (types : List Ty) => types.foldr (fun ty rest =>
    (marks.filter ty.has).flatMap fun m => rest.map (m :: ·)) [[]]
  let evaluate := fun ks e => follow out none_ ⟨0,none⟩ (List.map (fun v => ⟨v,none⟩) ks) e
  for i in p.invariants do
    match i.rule with
    | .holds e => discard <| pin (← evaluate [] e)
    | .every tys e =>
      for ks in tuples tys do discard <| pin (← evaluate ks e)
    | .sum outer inner part total =>
      -- For a direct table projection, group only the stored keys. The cost
      -- then depends on the number of entries, even with several dimensions.
      let direct := match part with
        | .read table args => if args == vars (outer.length + inner.length) then some table else none
        | _ => none
      let mut groups : Std.HashMap (List Nat) (List String) := {}
      let mut rows := if outer.isEmpty then [[]] else []
      if let some table := direct then
        for ((name,ks),value) in out do
          let os := ks.take outer.length
          if keysFit outer os then
            rows := os :: rows
            if name == table && keysFit inner (ks.drop outer.length) then
              groups := groups.insert os (value.text :: groups.getD os [])
      let sparse := direct.isSome && (match total with
        | .read _ args => args == vars outer.length
        | .lit 0 => true
        | _ => false)
      let columns := if direct.isSome then [] else tuples inner
      for os in (if sparse then rows.eraseDups else tuples outer) do
        let expected ← evaluate os total
        let mut terms := groups.getD os []
        for ks in columns do
          terms := (← evaluate (os ++ ks) part).text :: terms
        let actual := match terms with
          | [] => "0"
          | [one] => one
          | _ => s!"(+ {" ".intercalate terms})"
        need s!"(= {expected.text} {actual})"
    | .grows num den =>
      if !first then
        let a ← follow l none_ ⟨0,none⟩ [] num
        let b ← follow l none_ ⟨0,none⟩ [] den
        let c ← follow out none_ ⟨0,none⟩ [] num
        let d ← follow out none_ ⟨0,none⟩ [] den
        need s!"(<= (* {a.text} {d.text}) (* {c.text} {b.text}))"
  return out

/-- What another contract answers to a call that has failed so far. -/
def guessed (sig : Signature) : Reel (List Nat) := do
  let slots := flat sig.outputs
  if ["totalSupply","balanceOf"].contains sig.name then throw "what somebody holds"
  if tokenMethods.contains sig.name then return slots.map fun _ => 1
  let some told := (← get).tried | throw "a call"
  modify fun t => {t with tried := some (told.drop slots.length)}
  return (List.range slots.length).map fun i => told[i]?.getD (10^18)

partial def reel (p : Core.Spec) (first : Bool) (c : Ctx) (paid : Sym) (f : Seat') (b : Body) : Reel (Seat' × Option (List Sym)) := do
  if (← get).stopped then return (f,some [])
  match b with
  | .stop => return (f,none)
  | .ret es => return (f,some (← es.mapM fun e => (follow f.store c paid f.env e : Follow Sym)))
  | .branch _ test yes no rest => do
    let v ← (follow f.store c paid f.env test : Follow Sym)
    let (g,out) ← reel p first c paid f (if (← (pin v : Follow Nat)) = 0 then no else yes)
    if out.isSome then return (g,out) else reel p first c paid {g with env := f.env} rest
  | .inline _ _ _ args inner rest => do
    let vs ← args.mapM fun e => (follow f.store c paid f.env e : Follow Sym)
    let (g,out) ← reel p first c paid {f with env := vs} inner
    reel p first c paid {g with env := f.env ++ out.getD []} rest
  | .step _ _ s rest => do
    let ev (e : Expr) : Reel Sym := (follow f.store c paid f.env e : Follow Sym)
    let g ← match s with
      | .bind e => pure {f with env := f.env ++ [← ev e]}
      | .choose k test =>
        let v ← if (← get).tried.isSome then
            match pick (fun t ks => (f.store.read t ks).v) c (f.env.map (·.v)) k test with | .ok (some v) => pure v | _ => throw "a choice"
          else match (← get).choices.head?.join with | some v => pure v | none => throw "a choice"
        modify fun t => {t with choices := t.choices.tail}
        let n ← (unknown v : Follow Sym)
        let test_ (x : Sym) : Reel Unit := do discard <| (do pin (← follow f.store c paid (f.env ++ [x]) test) : Follow Nat)
        test_ n
        match k with
        | .only => pure ()
        | .least => if v > 0 then test_ (← (name (v-1) s!"(- {n.text} 1)" : Follow Sym))
        | .greatest => test_ (← (name (v+1) s!"(+ {n.text} 1)" : Follow Sym))
        pure {f with env := f.env ++ [n]}
      | .require e _ =>
        let q ← ev e
        if q.v = 0 then
          if q.t.isNone || (← get).tried.isNone then throw "a condition that no amount changes"
          (need s!"(not (= {q.text} 0))" : Follow Unit)
          modify fun t => {t with stopped := true}
        else discard <| (pin q : Follow Nat)
        pure f
      | .emit .. => pure f
      | .write t ks change =>
        let ks ← ks.mapM fun k => do (pin (← ev k) : Follow Nat)
        let u ← match change with
          | .set e => pure (Turn.set (← ev e)) | .add e => pure (Turn.add (← ev e)) | .sub e => pure (Turn.sub (← ev e)) | .solve _ => pure .solve
        pure {f with updates := f.updates ++ [((t,ks),u)]}
      | .call target sig es v _ during _ =>
        discard <| (pin (← ev target) : Follow Nat)
        let vs ← es.mapM ev
        for (s,x) in (flat sig.inputs).zip vs do (bounded (some (s.ty.bound.getD (2^256))) x : Follow Unit)
        discard <| ev v
        let (rs,later) ← if (← get).tried.isSome then pure (← guessed sig,[]) else
          let some h := (← get).calls.head? | throw "a call"
          let .returned rs := h.reply | throw "a reply"
          pure (rs,h.store)
        let l ← if during.isEmpty then pure f.store else (settle p first later f.store f.updates : Follow Shadow)
        let mut answers := []
        for ((k,v),i) in ((flat sig.outputs).zip rs).zipIdx do
          let free := !tokenMethods.contains sig.name && !(k.ty matches .address | .bool | .index _)
          let x ← if free then (unknown v : Follow Sym) else pure ⟨v,none⟩
          if free then
            (bounded (some (k.ty.bound.getD (2^256))) x : Follow Unit)
            modify fun t => {t with told := t.told.push (t.sent.size,i,x)}
          answers := answers ++ [x]
        modify fun t => {t with calls := t.calls.tail, sent := t.sent.push vs.toArray}
        pure {f with store := l, updates := if during.isEmpty then f.updates else [], env := f.env ++ answers}
      | .send target v _ during _ =>
        discard <| (pin (← ev target) : Follow Nat)
        let v ← ev v
        let l ← if during.isEmpty then pure f.store else do
          let later := (← get).calls.head?.elim [] (·.store)
          (settle p first later f.store f.updates : Follow Shadow)
        modify fun t => {t with calls := t.calls.tail, sent := t.sent.push #[v]}
        pure {f with store := l, updates := if during.isEmpty then f.updates else []}
      | .create .. => throw "a contract that creates others"
    reel p first c paid g rest

/-- A number of the history that depends on the amounts: its term, and the history with another number in its place. -/
structure Seen' where
  x : Sym
  put : Nat → Story → Story

/-- The unknown amounts by move and argument (the ether comes last), the conditions, and the numbers that the statement can see. -/
structure Script where
  amounts : Array (Nat × Nat × Sym) := #[]
  notes : Notes := {}
  seen : Array Seen' := #[]

/-- With `more` one more call that has failed so far, with the answers it got. -/
def script (p : Core.Spec) (t : Story) (more : Option (Entry × List Nat) := none) : Except String Script := do
  let mut l : Shadow := (compact t.first).map fun (k,v) => (k,⟨v,none⟩)
  let mut out : Script := {}
  for (e,i) in (t.entries ++ (more.map (·.1)).toList).zipIdx do
    let tried := if i < t.entries.length then none else more.map (·.2)
    let (m,args) := match e.input with
      | .method s args => (p.methods.find? (Method.canonical · == s),args)
      | _ => (p.receive,[])
    let some m := m | throw "a method"
    let edit (f : Entry → Entry) (t : Story) : Story := {t with entries := t.entries.modify i f}
    let step : Follow (Array (Nat × Nat × Sym) × Array Seen' × Shadow) := do
      let mut amounts := #[]
      let mut seen := #[]
      let mut env := []
      for ((s,v),k) in ((flat m.inputs).zip args).zipIdx do
        let free := match s.ty with | .address | .bool | .index _ => false | _ => true
        let x ← if free then unknown v else pure ⟨v,none⟩
        bounded (some (s.ty.bound.getD (2^256))) x
        if free then
          amounts := amounts.push (i,k,x)
          seen := seen.push ⟨x,fun n => edit fun e => match e.input with | .method s xs => {e with input := .method s (xs.set k n)} | _ => e⟩
        env := env ++ [x]
      let paid ← if m.payable then unknown e.ctx.value else pure ⟨e.ctx.value,none⟩
      if m.payable then
        bounded (some (10^30)) paid
        amounts := amounts.push (i,args.length,paid)
        seen := seen.push ⟨paid,fun n => edit fun e => {e with ctx := {e.ctx with value := n}}⟩
      let ((g,values),tape) ← (reel p false e.ctx paid {store := l, env} m.body).run {choices := e.choices, calls := e.calls, after := e.after, tried}
      let l' ← if tape.stopped then pure g.store else settle p false e.after g.store g.updates
      for (xs,j) in tape.sent.zipIdx do for (x,k) in xs.zipIdx do
        seen := seen.push ⟨x,fun n => edit fun e => {e with calls := e.calls.modify j fun h => {h with request := match h.request with
          | .call a v sig vs trust => .call a v sig (vs.set k n) trust | .send a _ gas => .send a n gas | q => q}}⟩
      for ((j,k,x),n) in tape.told.zipIdx do
        -- Behind the arguments and the ether.
        amounts := amounts.push (i,args.length+1+n,x)
        seen := seen.push ⟨x,fun v => edit fun e => {e with calls := e.calls.modify j fun h => {h with reply := match h.reply with
          | .returned vs => .returned (vs.set k v) | q => q}}⟩
      for (x,k) in (values.getD []).zipIdx do seen := seen.push ⟨x,fun n => edit fun e => {e with values := e.values.set k n}⟩
      for (key,x) in l' do seen := seen.push ⟨x,fun n => edit fun e => {e with after := (key,n) :: e.after.filter (·.1 != key)}⟩
      return (amounts,seen,l')
    let ((amounts,seen,l'),notes) ← step.run out.notes
    out := {amounts := out.amounts ++ amounts, notes, seen := out.seen ++ seen.filter (·.x.t.isSome)}
    l := l'
  return out

/-- The amounts of a creation by the place of the argument, the ether last, and the conditions as far as it comes with these arguments. -/
def birthScript (p : Core.Spec) (c : Ctx) (args : List Nat) : Except String (Array (Nat × Sym) × Notes) := do
  let m := p.creation
  let step : Follow (Array (Nat × Sym)) := do
    let mut amounts := #[]
    let mut env := []
    for ((s,v),k) in ((flat m.inputs).zip args).zipIdx do
      let free := match s.ty with | .address | .bool | .index _ => false | _ => true
      let x ← if free then unknown v else pure ⟨v,none⟩
      bounded (some (s.ty.bound.getD (2^256))) x
      if free then amounts := amounts.push (k,x)
      env := env ++ [x]
    let paid ← if m.payable then unknown c.value else pure ⟨c.value,none⟩
    if m.payable then
      bounded (some (10^30)) paid
      amounts := amounts.push (args.length,paid)
    let ((g,_),tape) ← (reel p true c paid {store := [], env} m.body).run {choices := [], calls := [], after := [], tried := some []}
    unless tape.stopped do discard <| settle p true [] g.store g.updates
    return amounts
  step.run {}

/-- Ways to break the statement. In each of them all numbers have to be positive. -/
abbrev Ways := List (List Int)

/-- What the ways say if one number of the history is larger by one, and two of them or one by two. Every value is computed once,
when a question needs it. -/
structure Reaction where
  base : Ways
  ones : Array Ways
  twos : Array (Array (Thunk Ways))

def Script.reaction (s : Script) (t : Story) (ways : Story → Ways) : Reaction where
  base := ways t
  ones := s.seen.map fun x => ways (x.put (x.x.v+1) t)
  twos := s.seen.mapIdx fun i x => s.seen.mapIdx fun j y => Thunk.mk fun _ =>
    if i = j then ways (x.put (x.x.v+2) t) else ways (y.put (y.x.v+1) (x.put (x.x.v+1) t))

/-- The question for the solver: amounts that break the statement in way `w`. The dependence on the numbers is taken as a
polynomial of the second degree. Where that is wrong, the amounts will not work and are thrown away. -/
def Script.question (s : Script) (f : Reaction) (w : Nat) : Option String := do
  let at_ (x : Ways) : Array Int := ((x[w]?).getD []).toArray
  let base := at_ f.base
  guard (!base.isEmpty)
  let ones := f.ones.map at_
  -- Only numbers that matter.
  let used := (Array.range s.seen.size).filter fun i => ones[i]? != some base
  guard (!used.isEmpty && used.size ≤ 40)
  let get (xs : Array Int) (k : Nat) : Int := xs[k]?.getD 0
  let twos := used.map fun i => used.map fun j =>
    if j < i then #[] else (((f.twos[i]?.bind (·[j]?)).map fun x => at_ x.get).getD #[])
  let int (n : Int) : String := if n < 0 then s!"(- {-n})" else toString n
  let mut asserts := ""
  for k in [0:base.size] do
    let b := get base k
    let mut sum := int b
    for (i,a) in used.zipIdx do
      let some x := s.seen[i]? | none
      let di := s!"(- {x.x.text} {x.x.v})"
      let ci := get (ones[i]?.getD #[]) k - b
      for (j,a') in used.zipIdx do
        if a' < a then continue
        let some y := s.seen[j]? | none
        let two := get ((twos[a]?.bind (·[a']?)).getD #[]) k
        let cj := get (ones[j]?.getD #[]) k - b
        if a = a' then
          let q := two - 2*ci - b
          -- q/2 * d * (d - 1) + c * d
          if ci != 0 then sum := sum ++ s!" (* {int ci} {di})"
          if q != 0 then sum := sum ++ s!" (div (* {int q} {di} (- {di} 1)) 2)"
        else
          let q := two - ci - cj - b
          if q != 0 then sum := sum ++ s!" (* {int q} {di} (- {y.x.text} {y.x.v}))"
    asserts := asserts ++ s!"(assert (> (+ 0 {sum}) 0))"
  return "".intercalate (s.notes.lines.toList.map Note.text) ++ asserts

/-- A process that answers questions until the search has to end. -/
structure Z3 where
  child : IO.Ref (IO.Process.Child {stdin := .piped, stdout := .piped, stderr := .null})
  /-- The time of `IO.monoMsNow` after which nobody waits for an answer. -/
  until_ : Nat

-- Z3 looks at its own limit only between some steps. The alarm ends the whole process if it does not.
def z3Program : String := "
import signal, sys, z3
print('ready', flush=True)
for line in sys.stdin:
    steps, most, names, text = line.rstrip('\\n').split('\\t')
    signal.setitimer(signal.ITIMER_REAL, int(most)/1000 + 1)
    try:
        s = z3.Solver(); s.set('rlimit', int(steps)); s.set('timeout', int(most)); s.set('random_seed', 1); s.from_string(text)
        r = s.check()
        m = s.model() if r == z3.sat else None
        print(' '.join(str(m.eval(z3.Int(n), model_completion=True)) for n in names.split()) if m else str(r), flush=True)
    except Exception:
        print('error', flush=True)
    signal.setitimer(signal.ITIMER_REAL, 0)
"

def Z3.child? : IO (Option (IO.Process.Child {stdin := .piped, stdout := .piped, stderr := .null})) := do
  try
    let python := (← IO.getEnv "HENCE_SOLVER_PYTHON").getD "python3"
    let child ← IO.Process.spawn {cmd := python, args := #["-c",z3Program], stdin := .piped, stdout := .piped, stderr := .null}
    -- Python without the module for Z3 ends at once.
    if (← child.stdout.getLine).trimAscii.toString = "ready" then return some child
    discard <| child.wait
    return none
  catch _ => return none

/-- For a search that has to end after `ms` milliseconds. -/
def Z3.start (ms : Nat) : IO (Option Z3) := do
  let end_ := (← IO.monoMsNow) + ms
  let some child ← Z3.child? | return none
  return some ⟨← IO.mkRef child,end_⟩

/-- An answer within five seconds, and before the end of the search. If the process had to be ended, the next question gets a new one. -/
def Z3.ask (z : Z3) (steps : Nat) (names : List String) (text : String) : IO (Option (List Nat)) := do
  let left := z.until_ - (← IO.monoMsNow)
  if left < 50 then return none
  let child ← z.child.get
  try
    child.stdin.putStr s!"{steps}\t{min left 5000}\t{" ".intercalate names}\t{text}\n"
    child.stdin.flush
    let line ← child.stdout.getLine
    if line.isEmpty then throw (.userError "ended")
    return (line.trimAscii.toString.splitOn " ").mapM String.toNat?
  catch _ =>
    try child.kill; discard <| child.wait catch _ => pure ()
    if let some new ← Z3.child? then z.child.set new
    return none

def Z3.stop (z : Z3) : IO Unit := do
  let child ← z.child.get
  try child.kill; discard <| child.wait catch _ => pure ()

/-- The line with its numbers, where every answer that a move gets stands in the move itself. -/
def exact (a : Arena) (l : Line) : Line × Course :=
  let (_,x) := replay a l
  replay a {l with moves := (literal x).zipWith (bs := x.story.entries.toArray) fun m e =>
    {m with told := (e.calls.flatMap fun h => match h.request, h.reply with
      | .call _ _ sig _ _, .returned vs => if tokenMethods.contains sig.name then [] else vs
      | _, _ => []).toArray.map Amount.lit}}

/-- The moves with other amounts. -/
def Script.fill (s : Script) (moves : Array Move) (ns : List Nat) : Array Move := (s.amounts.toList.zip ns).foldl (init := moves) fun moves ((i,k,_),n) =>
  moves.modify i fun m => if k < m.args.size then {m with args := m.args.set! k (.lit n)}
    else if k = m.args.size then {m with value := .lit n}
    else
      let j := k-m.args.size-1
      {m with told := (m.told ++ Array.replicate (j+1-m.told.size) (Amount.lit (10^18))).setIfInBounds j (.lit n)}

/-- Amounts with which a call goes through that has failed after this line. Each round asks for the condition that stopped it. -/
def unlocked (z : Z3) (a : Arena) (p : Core.Spec) (l : Line) (m : Move) (steps : Nat) : IO (Option Line) := do
  let (l0,x0) := exact a l
  let mut l := l0
  let mut x := x0
  let mut m := {m with value := .lit (m.value.read x.world), args := m.args.map fun n => .lit (n.read x.world), told := m.told.map fun n => .lit (n.read x.world)}
  for _ in [0:8] do
    if x.story.entries.length != l.moves.size || x.story.entries.any (!·.inside.isEmpty) then return none
    let d := m.deed x.world
    let e : Entry := {ctx := ⟨d.caller,d.target,d.value,0,x.world.time+m.wait⟩, input := d.input, store := [], after := []}
    let .ok s := script p x.story (some (e,(m.told.map (·.read x.world)).toList)) | return none
    let some ns ← z.ask steps (s.amounts.toList.map (·.2.2.text)) ("".intercalate (s.notes.lines.toList.map Note.text)) | return none
    let moves := s.fill (l.moves.push m) ns
    let (l',x') := replay a {l with moves}
    if l'.moves.size = moves.size then return some l'
    -- The calls before have to go through, and something has to change.
    if l'.moves.size != l.moves.size || moves == l.moves.push m then return none
    let some m' := moves.back? | return none
    m := m'; l := l'; x := x'
  return none

/-- Somebody who tries to create the contract, with what everybody has before. -/
structure Founder where
  creator : Nat
  args : List Nat
  purse : Purse
  paid : Nat := 0
  time : Nat := ({} : World).time

def Founder.course (p : Core.Spec) (me : Nat) (x : Founder) : Option Course := match ({purse := x.purse, time := x.time} : World).create p x.creator me x.paid x.args with
  | .ok g => g.records.back?.map fun (_,r) => {me, birth := r, world := g.world}
  | .error _ => none

/-- The same creation with amounts with which it goes through. Each round asks for the condition that stopped it, as in `unlocked`. -/
def Founder.helped (z : Z3) (p : Core.Spec) (me : Nat) (x : Founder) (steps : Nat) : IO (Option Course) := do
  let mut x := x
  for _ in [0:8] do
    if let some c := x.course p me then return some c
    let .ok (amounts,notes) := birthScript p ⟨x.creator,me,x.paid,x.paid,x.time⟩ x.args | return none
    if amounts.isEmpty then return none
    let some ns ← z.ask steps (amounts.toList.map (·.2.text)) ("".intercalate (notes.lines.toList.map Note.text)) | return none
    let y := (amounts.toList.zip ns).foldl (init := x) fun y ((k,_),n) =>
      if k < y.args.length then {y with args := y.args.set k n} else {y with paid := n}
    if y.args == x.args && y.paid == x.paid then return none
    x := y
  return x.course p me

/-- The line with amounts from the solver, if there are some that break the statement. -/
def solved (z : Z3) (a : Arena) (p : Core.Spec) (ways : Story → Ways) (l : Line) (steps : Nat) : IO (Option Line) := do
  let (l,x) := exact a l
  let t := x.story
  -- One entry for each move, or the numbers would go to the wrong call.
  -- The questions to Z3 know nothing about calls that come in meanwhile.
  if t.entries.length != l.moves.size || t.entries.any (!·.inside.isEmpty) then return none
  let .ok s := script p t | return none
  let f := s.reaction t ways
  let mut asked := 0
  let begun ← IO.monoMsNow
  for w in [0:f.base.length] do
    if asked ≥ 8 || (← IO.monoMsNow) > begun + 5000 then break
    let some q := s.question f w | continue
    asked := asked+1
    let some ns ← z.ask steps (s.amounts.toList.map (·.2.2.text)) q | continue
    let (l',_) := replay a {l with moves := s.fill l.moves ns}
    if l'.score > 0 then return some l'
  return none

/-- `explore`, where Z3 looks for amounts now and then: each order of calls is asked about once. -/
def exploreWith (a : Arena) (help : Option (Line → IO (Option Line)))
    (unlock : Option (Line → Move → IO (Option Line))) (seed : UInt64) (ms : Nat) (stop : Nat → IO Bool) : IO Report := do
  let asked ← IO.mkRef (∅ : Std.HashSet UInt64)
  explore a seed ms stop (unlock := fun l m => match unlock with | some f => f l m | none => return none) fun lines pick => do
    let some help := help | return none
    let old ← asked.get
    let new := lines.filter fun l => l.moves.size ≥ 2 && l.score > ruledOut && !old.contains l.shape
    let some l := new[pick % max new.size 1]? | return none
    asked.modify (·.insert l.shape)
    help l

end Hence.Core.Refute
