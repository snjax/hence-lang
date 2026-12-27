import Hence.Core.Exec.Answer
import Hence.Core.Spec.Replay

/-!
Runs a specification with numbers. `Spec.Record.replays` checks a run that somebody else has recorded; here the run is
computed, with the numbers that `= ?`, `min ?` and `max ?` ask for. Nothing in this file is trusted: a trace that it
finds counts only after `replays` has accepted each call.

The world has several contracts with their specifications, the ether of every address, and tokens without a
specification. Such a token is honest: `transfer` and `transferFrom` move exactly the amount and fail without cover.
-/
namespace Hence.Core.Refute
open Spec

/-- What an address holds of an asset. Ether is the asset zero. -/
abbrev Purse := List ((Nat × Nat) × Nat)

namespace Purse
def held (p : Purse) (asset who : Nat) : Nat := (p.lookup (asset,who)).getD 0
def put (asset who n : Nat) : Purse → Purse
  | [] => [((asset,who),n)]
  | (k,m) :: rest => if k = (asset,who) then (k,n) :: rest else (k,m) :: put asset who n rest
/-- Moves an amount, if there is enough of it. -/
def move (p : Purse) (asset a b n : Nat) : Option Purse :=
  if p.held asset a < n then none else
  let p := p.put asset a (p.held asset a - n)
  some (p.put asset b (p.held asset b + n))
def supply (p : Purse) (asset : Nat) : Nat := (p.filterMap fun ((a,_),n) => if a = asset then some n else none).sum
end Purse

/-- The methods that a token answers from what everybody holds. -/
def tokenMethods : List String := ["transfer","transferFrom","balanceOf","approve","totalSupply","mint","burn","burnFrom"]

/- ## Moves -/

/-- Where an amount of the world stands. -/
inductive Place where
  | purse (asset who : Nat)
  | field (host : Nat) (table : String) (keys : List Nat)
  /-- What somebody received last. Trading back exactly that amount is a common step. -/
  | got (asset who : Nat)
  | time
  deriving Repr, BEq

inductive Amount where
  | lit (n : Nat)
  /-- `n / d` of what stands there, and `more` or `less` than that. -/
  | part (p : Place) (n d more less : Nat)
  /-- What stands at two places together, for example a debt and its fee. -/
  | sum (p q : Place)
  deriving Repr, BEq, Inhabited

/-- A call that comes in while the contract waits for another one. -/
structure Visit where
  caller : Nat
  method : Option String
  value : Amount := .lit 0
  args : Array Amount := #[]
  deriving Repr, BEq

structure Move where
  caller : Nat
  target : Nat
  method : Option String
  value : Amount := .lit 0
  args : Array Amount := #[]
  wait : Nat := 0
  /-- What other contracts answer from now on, see `World.told`. -/
  told : Array Amount := #[]
  /-- So many equal calls, one after the other. -/
  times : Nat := 1
  /-- What others do when the contract first waits for them and lets them in. -/
  inside : Array Visit := #[]
  deriving Repr, BEq

/- ## The world -/

/-- The signatures that a body calls. -/
def signatures : Body → List String
  | .stop | .ret _ => []
  | .step _ _ (.call _ sig ..) rest => sig.canonical :: signatures rest
  | .step _ _ _ rest => signatures rest
  | .branch _ _ x y rest => signatures x ++ signatures y ++ signatures rest
  | .inline _ _ _ _ x rest => signatures x ++ signatures rest

/-- The selectors of the methods that a contract has or calls. A hash takes longer than a whole call, so each is computed once. -/
def selectors (p : Core.Spec) : List (String × Nat) :=
  let every := p.creation :: p.methods ++ p.receive.toList
  (p.methods.map (·.canonical) ++ every.flatMap (signatures ·.body)).eraseDups.map fun x => (x,EVM.methodID x)

/-- A contract in the world. While it calls others only the methods of an open window can be entered. -/
structure Hosted where
  spec : Core.Spec
  store : Store := []
  busy : Bool := false
  window : Option (Store × List String) := none
  /-- It is answering a view. A view calls others statically, so its own views stay open. -/
  looks : Bool := false
  /-- All histories from one beginning share this. -/
  selectors : Thunk (List (String × Nat)) := Thunk.mk fun _ => Refute.selectors spec

def Hosted.selector (h : Hosted) (x : String) : Nat := (h.selectors.get.lookup x).getD (EVM.methodID x)

structure World where
  time : Nat := 1000000000
  purse : Purse := []
  hosts : List (Nat × Hosted) := []
  /-- What contracts without a specification have answered, for example a price. The same question gets the same answer
      until something new is told. -/
  known : List ((Nat × String × List Nat) × List Nat) := []
  /-- What somebody received in the last transaction in which they received some of this. -/
  got : Purse := []
  /-- New answers, for the next questions. -/
  told : List Nat := []
  /-- Who comes in when the next contract waits. -/
  inside : List Visit := []
  /-- So many contracts were created by others. -/
  children : Nat := 0

namespace World
def host (w : World) (a : Nat) : Option Hosted := w.hosts.lookup a
def withHost (w : World) (a : Nat) (h : Hosted) : World :=
  {w with hosts := if (w.host a).isSome then w.hosts.map fun (b,g) => if b = a then (b,h) else (b,g) else w.hosts ++ [(a,h)]}
end World

/-- One transaction, or a call inside of one. -/
structure Deed where
  caller : Nat
  target : Nat
  value : Nat := 0
  input : Input
  deriving Repr

inductive Stop where
  /-- The call reverts. -/
  | fail (why : String)
  /-- The specification has no result, or this program cannot find it. -/
  | stuck (why : String)
  deriving Repr

def Place.read (w : World) : Place → Nat
  | .purse a b => w.purse.held a b
  | .field h t ks => match w.host h with | some x => x.store.state t ks | none => 0
  | .got a b => w.got.held a b
  | .time => w.time

def Amount.read (w : World) : Amount → Nat
  | .lit n => n
  | .part p n d more less => p.read w * n / max d 1 + more - less
  | .sum p q => p.read w + q.read w

def Move.deed (w : World) (m : Move) : Deed := {
  caller := m.caller, target := m.target, value := m.value.read w
  input := match m.method with | some s => .method s (m.args.map (·.read w)).toList | none => .plain}

def Visit.deed (w : World) (target : Nat) (m : Visit) : Deed := {
  caller := m.caller, target := target, value := m.value.read w
  input := match m.method with | some s => .method s (m.args.map (·.read w)).toList | none => .plain}

/- ## The numbers that a condition asks for -/

/-- The least number from `lo` on, up to `top`, where a condition with one change holds. -/
def bisect (holds : Nat → Bool) (lo top : Nat) : Option Nat := Id.run do
  if holds lo then return some lo
  let mut a := lo
  let mut d := 1
  while !holds (lo+d) do
    a := lo+d
    d := 2*d
    if lo+d > top then return none
  let mut b := lo+d
  while b-a > 1 do
    let m := (a+b)/2
    if holds m then b := m else a := m
  return some b

def largest : Nat := 2^512

def pick (s : State) (c : Ctx) (env : List Nat) (k : Choice) (test : Expr) : Except Stop (Option Nat) :=
  -- As a polynomial the condition is evaluated much faster.
  let value : Nat → Option Nat := match test.sign s c env with
    | some P => fun n => some (if 0 ≤ P.eval n then 1 else 0)
    | none => fun n => test.eval s c (env ++ [n])
  match k with
  | .least => .ok (bisect (value · == some 1) 0 largest)
  | .greatest =>
    if value 0 != some 1 then .ok none else
    match bisect (value · != some 1) 0 largest with
    | some (n+1) => .ok (some n)
    | _ => .ok none
  | .only => match test with
    | .op .eq x y =>
      let side (e : Expr) (n : Nat) := e.eval s c (env ++ [n])
      match side x 0, side y 0 with
      | some a, some b =>
        if a = b then .ok (some 0) else
        let turned (n : Nat) : Bool := match side x n, side y n with
          | some u, some v => if a < b then v ≤ u else u ≤ v
          | _, _ => true
        match bisect turned 0 largest with
        | some n => .ok (if side x n == side y n && (side x n).isSome then some n else none)
        | none => .ok none
      | _, _ => .error (.stuck "a choice whose equation has no value at zero")
    | _ => .error (.stuck "a choice that is not an equation")

/- ## Calls -/

/-- What a run has recorded so far. The records of calls inside stand before the one that made them. -/
structure Log' where
  world : World
  records : Array (Nat × Record) := #[]

abbrev Run := EStateM Stop Log'

structure Seen where
  choices : Array (Option Nat) := #[]
  calls : Array Heard := #[]

/-- Each place once, without zeros. -/
def compact (l : Store) : Store := Id.run do
  let mut out : Array ((String × List Nat) × Nat) := #[]
  let mut seen : List (String × List Nat) := []
  for (k,v) in l do
    if seen.contains k then continue
    seen := k :: seen
    if v != 0 then out := out.push (k,v)
  return out.toList

/-- The addresses of contracts that others create, from here on. Nobody else in the search has one of these. -/
def firstChild : Nat := 2^100

private def fail {α} (why : String) : StateT Seen Run α := throw (.fail why)

private def value {α} (why : String) : Option α → StateT Seen Run α
  | some v => pure v
  | none => fail why

mutual
/-- A token without a specification. -/
partial def token (me asset : Nat) (sig : Signature) (args : List Nat) : Run (List Nat) := do
  let move (a b n : Nat) : Run (List Nat) := do
    let w := (← get).world
    match w.purse.move asset a b n with
    | some p => modify ({· with world := {w with purse := p}}); return sig.outputs.map fun _ => 1
    | none =>
      -- Honest tokens do one or the other. Whoever asks for a `true` sees no difference, and who ignores the answer does.
      if let [k] := flat sig.outputs then if k.wire matches .bool | .ack then return [0]
      throw (.fail "the token is not covered")
  let done := sig.outputs.map fun _ => 1
  let burn (a n : Nat) : Run (List Nat) := do
    let p := (← get).world.purse
    if p.held asset a < n then throw (.fail "the token is not covered")
    modify fun g => {g with world := {g.world with purse := p.put asset a (p.held asset a - n)}}
    return done
  match sig.name, args with
  | "transfer", [b,n] => move me b n
  | "transferFrom", [a,b,n] => move a b n
  | "balanceOf", [a] => return [(← get).world.purse.held asset a]
  | "totalSupply", [] => return [(← get).world.purse.supply asset]
  | "mint", [b,n] => modify (fun g => {g with world := {g.world with purse := g.world.purse.put asset b (g.world.purse.held asset b + n)}}); return done
  | "burnFrom", [a,n] | "burn", [a,n] => burn a n
  | "burn", [n] => burn me n
  | "approve", _ => return sig.outputs.map fun _ => 1
  | name, _ =>
    let w := (← get).world
    let slots := flat sig.outputs
    match w.known.lookup (asset,name,args), w.told with
    | some old, [] => return old
    | _, told =>
      -- An answer that does not fit would only make the call fail.
      let fit (k : Slot) (n : Nat) : Nat := [k.ty.bound,match k.wire with | .uint b => some (2^b) | .int b => some (2^(b-1)) | .bytes32 => some (2^256) | .bytes n => some (2^(8*n)) | .pair => some (2^512) | .string => none | .address => some (2^160) | .bool | .ack => some 2].foldl
        (fun n b => match b with | some b => n % max b 1 | none => n) n
      let rs := slots.zipIdx.map fun (k,i) => fit k (told[i]?.getD (10^18))
      modify ({· with world := {w with told := told.drop slots.length, known := ((asset,name,args),rs) :: w.known.filter (·.1 != (asset,name,args))}})
      return rs

partial def commit (p : Core.Spec) (first : Bool) (l : Store) (us : List Update) : StateT Seen Run Store :=
  match l.commit p first us with
  | some (some l) => return l
  | some none => fail "the changes cannot be booked"
  | none => throw (.stuck s!"{p.name}: no result for the changes")

partial def step (p : Core.Spec) (first : Bool) (c : Ctx) (f : Seat) (s : Spec.Step) : StateT Seen Run Seat := do
  let ev (e : Expr) := value "an undefined value" (f.frame.eval c e)
  let evs (es : List Expr) := value "an undefined value" (f.frame.evalAll c es)
  let ask (q : Request) (window : Option (Store × List String)) (l : Store) (run : Run (List Nat)) : StateT Seen Run (Store × List Nat) := do
    let some me := (← getThe Log').world.host c.self | throw (.stuck "no such contract")
    modifyThe Log' fun g => {g with world := g.world.withHost c.self {me with store := l, busy := true, window := window}}
    let answer ← run
    let w := (← getThe Log').world
    let some me' := w.host c.self | throw (.stuck "no such contract")
    modifyThe Log' fun g => {g with world := w.withHost c.self {me' with busy := me.busy, window := me.window}}
    modify fun x => {x with calls := x.calls.push ⟨q,window,.returned answer,me'.store⟩}
    return (me'.store,answer)
  -- Before others can come in, the changes so far are stored.
  let opening (during : List String) : StateT Seen Run (Store × Option (Store × List String) × List Update) := do
    if during.isEmpty then return (f.store,none,f.updates)
    let l ← commit p first f.store f.updates
    return (l,some (l,during),[])
  let visitors (window : Option (Store × List String)) : Run Unit := do
    if window.isSome then
      let visits := (← get).world.inside
      modify fun g => {g with world := {g.world with inside := []}}
      for m in visits do discard <| enter (m.deed (← get).world c.self)
  match s with
  | .bind e => return {f with env := f.env ++ [← ev e]}
  | .choose k test =>
    let n ← match pick f.store.state c f.env k test with | .ok n => pure n | .error e => throw e
    modify fun x => {x with choices := x.choices.push n}
    return {f with env := f.env ++ [← value "no such number" n]}
  | .require test _ => if (← ev test) = 0 then fail "a condition of the source" else return f
  | .write table keys change =>
    return {f with updates := f.updates ++ [⟨table,← evs keys,← value "an undefined value" (change.eval f.frame c)⟩]}
  | .emit event es =>
    let vs ← evs es
    let some d := p.events.find? (·.name == event) | fail "no such event"
    if accepts (d.inputs.map Prod.fst) vs then return {f with logs := f.logs ++ [⟨event,vs⟩]} else fail "an event value too large"
  | .call target sig es v trust during _ =>
    let a ← ev target
    let vs ← evs es
    let v ← ev v
    if !(accepts sig.inputs vs && v < 2^256) then fail "an argument too large"
    let (l,window,us) ← opening during
    -- A call reverts if there is no code, and nobody can put any there.
    if a = 0 then fail "an address without code"
    let (l,rs) ← ask (.call a v sig vs trust) window l do
      if let some other := (← get).world.host a then
        -- The caller reads the answer by its own declaration.
        -- It finds its method by the selector. The same name has the same selector, and without any such method only `receive any()` answers.
        let q : Request := .call a v sig vs trust
        let me := (← get).world.host c.self
        let input := if other.spec.methods.any (·.canonical == sig.canonical) then .method sig.canonical vs else
          let wanted := (me.map (·.selector sig.canonical)).getD (EVM.methodID sig.canonical)
          if other.spec.any || other.spec.methods.any (other.selector ·.canonical == wanted) then q.seen other.spec else .invalid
        let given ← enter ⟨c.self,a,v,input⟩
        match Request.hears (declares other.spec input) given q with
        | .returned rs => return rs
        | .failed _ => throw (.fail "too short an answer")
      else
        let w := (← get).world
        let some q := w.purse.move 0 c.self a v | throw (.fail "too little ether")
        modify ({· with world := {w with purse := q}})
        visitors window
        token c.self a sig vs
    if !accepts sig.outputs rs then fail "a malformed answer"
    return {f with store := if during.isEmpty then f.store else l, updates := us, env := f.env ++ rs}
  | .send target v gas during _ =>
    let a ← ev target
    let v ← ev v
    if 2^256 ≤ v then fail "an amount too large"
    let (l,window,us) ← opening during
    let (l,_) ← ask (.send a v gas) window l do
      if ((← get).world.host a).isSome then enter ⟨c.self,a,v,.plain⟩ else
        let w := (← get).world
        match w.purse.move 0 c.self a v with
        | some q => modify ({· with world := {w with purse := q}}); visitors window; return []
        | none => throw (.fail "too little ether")
    return {f with store := if during.isEmpty then f.store else l, updates := us}
  | .create name slots es v _ =>
    let vs ← evs es
    let v ← ev v
    if !(accepts slots vs && v < 2^256) then fail "an argument too large"
    -- What the new contract does later is not followed. It has an address, and the ether is there.
    let (_,rs) ← ask (.create name slots vs v) none f.store do
      let w := (← get).world
      let a := firstChild + w.children
      let some q := w.purse.move 0 c.self a v | throw (.fail "too little ether")
      modify ({· with world := {w with purse := q, children := w.children+1}})
      return [a]
    return {f with env := f.env ++ rs}

/-- The values that a method has returned, or the variables at the end of the block. -/
partial def body (p : Core.Spec) (first : Bool) (c : Ctx) (f : Seat) : Body → StateT Seen Run (Seat × Option (List Nat))
  | .stop => return (f,none)
  | .ret es => return (f,some (← value "an undefined value" (f.frame.evalAll c es)))
  | .step _ _ s rest => do body p first c (← step p first c f s) rest
  | .branch _ test yes no rest => do
    let v ← value "an undefined value" (f.frame.eval c test)
    let (g,out) ← body p first c f (if v = 0 then no else yes)
    if out.isSome then return (g,out) else body p first c {g with env := f.env} rest
  | .inline _ _ _ args inner rest => do
    let vs ← value "an undefined value" (f.frame.evalAll c args)
    let (g,out) ← body p first c {f with env := vs} inner
    body p first c {g with env := f.env ++ out.getD []} rest

/-- Runs a method of the contract at `me`, whose ether has arrived already, and records it. -/
partial def method (p : Core.Spec) (first : Bool) (m : Method) (d : Deed) (door : Door) (args : List Nat) : Run (List Nat) := do
  let w := (← get).world
  let some h := w.host d.target | throw (.stuck "no such contract")
  let c : Ctx := ⟨d.caller,d.target,d.value,w.purse.held 0 d.target,w.time⟩
  if !accepts m.inputs args || (d.value != 0 && !m.payable) then throw (.fail "a bad call")
  modify fun g => {g with world := g.world.withHost d.target {h with looks := m.view}}
  let store := if first then [] else h.store
  let ((l,vs,logs),seen) ← (do
    let (g,out) ← body p first c {store := store, env := args} m.body
    let vs := out.getD []
    if !accepts m.outputs vs then fail "a result too large"
    return (← commit p first g.store g.updates,vs,g.logs) : StateT Seen Run (Store × List Nat × List Spec.Log)).run {}
  let l := compact l
  let w := (← get).world
  let some h' := w.host d.target | throw (.stuck "no such contract")
  let record : Record := ⟨door,c,store,seen.choices.toList,seen.calls.toList,.done l vs logs⟩
  set ({(← get) with world := w.withHost d.target {h' with store := l, looks := h.looks}, records := (← get).records.push (d.target,record)} : Log')
  return vs

/-- A call to a contract with a specification. -/
partial def enter (d : Deed) : Run (List Nat) := do
  let w := (← get).world
  let some h := w.host d.target | throw (.stuck "no such contract")
  let some q := w.purse.move 0 d.caller d.target d.value | throw (.fail "too little ether")
  let m := match d.input with
    | .plain => h.spec.receive
    | .method sig _ => h.spec.methods.find? (·.canonical == sig)
    | .invalid => none
  let some m := m | throw (.fail "no such method")
  let looks := h.looks && m.view
  if h.busy && !looks && !h.window.any (·.2.contains m.name) then throw (.fail "the contract is busy")
  modify ({· with world := {w with purse := q}})
  let args := match d.input with | .method _ args => args | _ => []
  method h.spec false m d (if h.busy && !looks then .reenter h.window d.input else .enter d.input) args
end

/-- What a transaction does to the world, with a record of every call. -/
def World.act (w : World) (d : Deed) : Except Stop (List Nat × Log') := match (enter d).run {world := w} with
  | .ok vs g => .ok (vs,g)
  | .error e _ => .error e

/-- A new contract at the address `target`. -/
def World.create (w : World) (p : Core.Spec) (caller target value : Nat) (args : List Nat) : Except Stop Log' :=
  match w.purse.move 0 caller target value with
  | none => .error (.fail "too little ether")
  | some q =>
    let w := {w with purse := q}.withHost target {spec := p}
    match (method p true p.creation ⟨caller,target,value,.invalid⟩ (.create args) args).run {world := w} with
    | .ok _ g => .ok g
    | .error e _ => .error e

end Hence.Core.Refute
