import Hence.Core.Refute.Run
import Hence.Core.Refute.Saga
import Hence.Core.Spec.Export
import Std.Data.HashMap

/-!
Searches a sequence of transactions that some people gain from, or that breaks another statement about a world.

A sequence is kept as moves whose amounts refer to the world at that time, for example "all shares that the caller has".
So it stays sensible when an earlier amount changes. The search makes sequences at random, completes each one with the
moves that help most, and then improves the amounts by the size of the gain. Finding nothing shows nothing.
-/
namespace Hence.Core.Refute
open Spec

/- ## Random numbers -/

/-- The state of a search: random bits, and how often a call by somebody went through and kept the premises. -/
structure Dice where
  bits : UInt64
  odds : Std.HashMap UInt64 (Nat × Nat) := {}
  /-- How many new calls were tried, those that failed included. -/
  calls : Nat := 0
  /-- The methods that went through after each beginning and changed something that the statement speaks about. -/
  reach : Std.HashMap Nat (List UInt64) := {}

abbrev Rand := StateM Dice

def Rand.from {α} (x : Rand α) (seed : UInt64) : α := (x.run {bits := seed}).1

def bits : Rand Nat := do
  let mut x := (← get).bits
  x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
  modify ({· with bits := x})
  return (x >>> 11).toNat

def below (n : Nat) : Rand Nat := return (← bits) % max n 1
def among {α} (xs : Array α) (d : α) : Rand α := return xs[← below xs.size]?.getD d
def chance (n : Nat) : Rand Bool := return (← below 100) < n

/-- A transfer outside the specified calls. Asset zero represents ether. -/
structure Funding where
  token : Nat
  sender : Nat
  recipient : Nat
  amount : Nat
  deriving BEq, Repr

/-- One transaction of a trace, with the time before it. -/
structure Played where
  wait : Nat
  deed : Deed
  values : List Nat
  records : Array (Nat × Record)
  told : Array Nat := #[]
  /-- It has changed no balance and no state, like a payment of nothing. -/
  hollow : Bool := false
  times : Nat := 1
  inside : Array Visit := #[]
  funding : Option Funding := none

/-- The same balances and states. An entry that is zero says as much as none. -/
def World.same (v w : World) : Bool :=
  let real {α : Type} (xs : List (α × Nat)) := xs.filter (·.2 != 0)
  real v.purse == real w.purse && (v.hosts.map fun (a,h) => (a,real h.store)) == (w.hosts.map fun (a,h) => (a,real h.store))

private def fundingKind (asset : Nat) : String :=
  if asset == 0 then "#ether" else "transfer(address,uint256)"

private def directPayment (w : World) (m : Move) : Except Stop (World × Played) := do
  let tx := m.deed w
  -- The reserved move has no ABI selector. Only the ledger changes, even for a payable recipient.
  let .method kind [to,qty] := tx.input | throw (.stuck "expected a direct transfer")
  unless kind == fundingKind tx.target && tx.value == 0 && m.times == 1 && m.told.isEmpty && m.inside.isEmpty &&
      tx.caller != 0 && tx.caller != tx.target && (w.host tx.caller).isNone && (w.host to).isSome do
    throw (.stuck "invalid direct transfer")
  unless 0 < qty && qty < 2^256 && w.purse.held tx.target to + qty < 2^256 do
    throw (.fail "amount outside the ledger range")
  let some updated := w.purse.move tx.target tx.caller to qty | throw (.fail "insufficient funds")
  let payment : Funding := ⟨tx.target,tx.caller,to,qty⟩
  let after := {w with purse := updated, time := w.time + m.wait, got := w.got.put tx.target to qty}
  return (after, {deed := tx, wait := m.wait, records := #[], values := if tx.target == 0 then [] else [1], funding := some payment})

def Move.play (w : World) (m : Move) : Except Stop (World × Played) := do
  if (w.host m.target).isNone then return ← directPayment w m
  let w := {w with time := w.time + m.wait, told := (m.told.map (·.read w)).toList, inside := m.inside.toList}
  let d := m.deed w
  let mut (vs,g) ← w.act d
  for _ in [1:m.times] do
    let (vs',g') ← {g.world with inside := m.inside.toList}.act d
    vs := vs'; g := {g' with records := g.records ++ g'.records}
  let got := g.world.purse.foldl (init := w.got) fun got ((a,b),n) =>
    let before := w.purse.held a b
    if before < n then got.put a b (n - before) else got
  return ({g.world with told := [], inside := [], got := got},⟨m.wait,d,vs,g.records,m.told.map (·.read w),w.same g.world,m.times,m.inside,none⟩)

/- ## What can be tried -/

structure Way where
  target : Nat
  /-- `none` is a plain payment. -/
  method : Option String
  slots : Array Slot
  payable : Bool
  /-- What others can call while this one waits. -/
  during : List String := []

/-- What has happened so far: the creation of the contract at `me` and the transactions after it. -/
structure Course where
  me : Nat
  birth : Record
  world : World
  played : Array Played := #[]
  /-- The creations of all contracts, if there are several. They stand at the addresses from `me` on. -/
  family : List Record := []
  /-- Which of the beginnings it comes from. -/
  start : Nat := 0

instance : Inhabited World := ⟨{time := 0}⟩
instance : Inhabited Course := ⟨⟨0,⟨.enter .plain,⟨0,0,0,0,0⟩,[],[],[],.fail .empty⟩,default,#[],[],0⟩⟩

def _root_.Hence.Core.Spec.Record.asStep (r : Record) (i : Input) : Step := match r.result with
  | .done l vs logs => ⟨r.ctx,i,r.store,r.choices,r.calls,l,vs,logs⟩
  | .fail _ => ⟨r.ctx,i,r.store,r.choices,r.calls,[],[],[]⟩
/-- A creation, without calls after it. -/
def _root_.Hence.Core.Spec.Record.asStory (r : Record) : Story :=
  let e := r.asStep .plain
  ⟨r.ctx,match r.door with | .create args => args | _ => [],r.choices,e.after,e.values,e.logs,[]⟩
/-- Puts one call in front of others. -/
def Scene.before : Scene → Scene → Scene
  | .nil, rest => rest
  | .step k e inner _, rest => .step k e inner rest

/-- The course as data that a proof can use. The calls to other contracts are not a part of it. -/
def Course.story (x : Course) : Story :=
  let step := Record.asStep
  -- Those who come in while a call waits end before it, so their records stand in front of its own.
  let entries := x.played.toList.flatMap fun p => (p.records.foldl (init := (([] : List Entry),([] : List Step))) fun (es,ins) (at_,r) =>
    match at_ == x.me, r.door with
    | true, .enter i =>
      let e := step r i
      ({e with inside := if ins.isEmpty then [] else List.replicate (e.calls.findIdx (·.window.isSome)) [] ++ [ins.reverse]} :: es,[])
    | true, .reenter _ i => (es,step r i :: ins)
    | _, _ => (es,ins)).1.reverse
  {x.birth.asStory with entries}

/-- Positions count completed outer transactions. A child call never advances the clock.
    Compute this only for the final replay, outside the scoring loop. -/
def Course.payments (x : Course) : List (Nat × Funding) := Id.run do
  let mut pos := 0
  let mut result := #[]
  for tx in x.played do
    match tx.funding with
    | some payment => result := result.push (pos,payment)
    | none => pos := pos + tx.times
  return result.toList

/-- The same for several contracts. A call of one of them to another ends before its own, so it stands directly in front of it. -/
def Course.saga (x : Course) : Saga :=
  let size := x.family.length
  let all := x.played.toList.flatMap (·.records.toList) |>.filter fun (at_,_) => x.me ≤ at_ && at_ < x.me + size
  -- The calls that nobody has claimed yet, the last one first.
  let tops := all.foldl (init := ([] : List (Nat × Scene))) fun done (at_,r) =>
    let i := match r.door with | .enter i | .reenter _ i => i | .create _ => .plain
    let own := done.takeWhile (·.1 = at_)
    let inner := own.foldl (init := Scene.nil) fun rest (_,c) => c.before rest
    (r.ctx.sender,.step (at_ - x.me) (r.asStep i) inner .nil) :: done.drop own.length
  ⟨x.family.map Record.asStory,tops.foldl (init := Scene.nil) fun rest (_,c) => c.before rest⟩

structure Arena where
  /-- Contracts right after their creation. Each attempt takes one of them. -/
  starts : Array Course
  /-- Who sends the transactions. -/
  callers : Array Nat
  /-- Which methods somebody calls, by contract and signature. Without this everybody calls everything. -/
  may : Nat → Nat → Option String → Bool := fun _ _ _ => true
  /-- How far the statement is broken. It is refuted where this is positive. -/
  score : Course → Int
  /-- Other addresses that can be an argument. -/
  others : Array Nat := #[]
  longest : Nat := 10
  /-- How many calls more where others do what one of them did, and need tokens for it: they are given and approved first. -/
  spare : Nat := 6
  /-- The fields that the statement speaks about, and the empty name for what people have. Without any, everything counts. -/
  watched : List String := []
  /-- The statement speaks about the calls themselves, so a view can break it although it changes nothing. -/
  looks : Bool := false
  /-- The methods at which a proof has stopped. A history that breaks the statement probably ends in one of them. -/
  ends : List String := []

/-- Whether something has changed that the statement speaks about. -/
def Arena.touched (a : Arena) (old new : World) : Bool :=
  let fields (w : World) : List (List ((String × List Nat) × Nat)) := w.hosts.map fun (_,h) =>
    List.filter (fun (x : (String × List Nat) × Nat) => x.2 != 0 && a.watched.contains x.1.1) h.store
  a.watched.isEmpty || (a.watched.contains "" && old.purse != new.purse) || fields old != fields new

/-- The methods that a contract lets others call while it waits. -/
def opened : Body → List String
  | .stop | .ret _ => []
  | .step _ _ s rest => s.during ++ opened rest
  | .branch _ _ x y rest => opened x ++ opened y ++ opened rest
  | .inline _ _ _ _ x rest => opened x ++ opened rest

def _root_.Hence.Core.Spec.Method.way (t : Nat) (m : Method) : Way := ⟨t,some m.canonical,(flat m.inputs).toArray,m.payable,(opened m.body).eraseDups⟩

/-- What can change something. -/
def World.ways (w : World) : Array Way := (w.hosts.flatMap fun (t,h) =>
  (h.spec.methods.filter (!·.view)).map (·.way t) ++ (h.spec.receive.map fun _ => ⟨t,none,#[],true,[]⟩).toList).toArray

def World.views (w : World) : Array Way := (w.hosts.flatMap fun (t,h) => (h.spec.methods.filter (·.view)).map (·.way t)).toArray

mutual
def lits : Expr → List Nat
  | .lit n => [n]
  | .var _ | .ctx _ => []
  | .read _ ks => litsAll ks
  | .op _ x y => lits x ++ lits y
  | .ite x y z => lits x ++ lits y ++ lits z
def litsAll : List Expr → List Nat
  | [] => []
  | e :: es => lits e ++ litsAll es
end

/-- The numbers in the conditions of a specification. -/
def constants (p : Core.Spec) : List Nat :=
  let rule : Rule → List Nat
    | .holds e | .every _ e => lits e
    | .grows x y | .sum _ _ x y => lits x ++ lits y
  let rec body : Body → List Nat
    | .stop => []
    | .ret es => litsAll es
    | .step _ _ s rest => (match s with
      | .bind e | .choose _ e | .require e _ => lits e
      | .write _ ks c => litsAll ks ++ (match c with | .set e | .add e | .sub e => lits e | .solve _ => [])
      | _ => []) ++ body rest
    | .branch _ e x y rest => lits e ++ body x ++ body y ++ body rest
    | .inline _ _ _ es b rest => litsAll es ++ body b ++ body rest
  p.invariants.flatMap (rule ·.rule) ++ p.methods.flatMap (body ·.body) ++ body p.creation.body

/-- The contracts that a method calls: the table that holds the address, and the called method. -/
def called : Body → List (String × Signature)
  | .stop | .ret _ => []
  | .step _ _ (.call (.read t _) sig ..) rest => (t,sig) :: called rest
  | .step _ _ _ rest => called rest
  | .branch _ _ x y rest => called x ++ called y ++ called rest
  | .inline _ _ _ _ x rest => called x ++ called rest
/-- All of them in a specification. -/
def _root_.Hence.Core.Spec.called (p : Core.Spec) : List (String × Signature) :=
  (p.methods.flatMap fun m => Refute.called m.body) ++ Refute.called p.creation.body ++ (p.receive.map (Refute.called ·.body)).getD []

/-- The contract uses the block time. The text of the specification names it like this. -/
def usesTime (p : Core.Spec) : Bool := (p.json.compress.splitOn "\"time\"").length > 1

structure Setup where
  arena : Arena
  ways : Array Way
  known : Array Nat
  addresses : Array Nat
  /-- How many numbers other contracts can be asked for. -/
  asked : Nat := 0
  /-- The contracts themselves. -/
  hosts : Array Nat := #[]
  /-- Keep a line for each order of magnitude. -/
  sized : Bool := true
  /-- Addresses whose methods observe the external token ledger. -/
  readers : Array Nat := #[]
  /-- A forced payment can affect a balance query or enable an outgoing payment. -/
  etherUsers : Array Nat := #[]
  /-- The views, if they matter for the statement. -/
  views : Array Way := #[]

def Setup.way? (s : Setup) (target : Nat) (method : Option String) : Option Way :=
  let is (y : Way) : Bool := y.target = target && y.method == method
  s.ways.find? is <|> s.views.find? is

/-- The numbers that a method asks other contracts for. The methods of a token are answered without them. -/
def asks : Body → Nat
  | .stop | .ret _ => 0
  | .step _ _ (.call _ sig ..) rest =>
    (if tokenMethods.contains sig.name then 0 else (flat sig.outputs).length) + asks rest
  | .step _ _ _ rest => asks rest
  | .branch _ _ x y rest => asks x + asks y + asks rest
  | .inline _ _ _ _ x rest => asks x + asks rest

mutual
private def observesEther : Expr → Bool
  | .ctx .balance => true
  | .read _ keys => anyBalance keys
  | .op _ a b => observesEther a || observesEther b
  | .ite c a b => observesEther c || observesEther a || observesEther b
  | _ => false
private def anyBalance : List Expr → Bool
  | [] => false
  | e :: es => observesEther e || anyBalance es
end

private def etherStep : Spec.Step → Bool
  | .bind e | .choose _ e | .require e _ => observesEther e
  | .write _ ks change => anyBalance ks || anyBalance change.exprs
  | .emit _ es => anyBalance es
  | .send .. => true
  | .call to _ args value .. => !value.same (.lit 0) || observesEther to || anyBalance args
  | .create _ _ args value .. => !value.same (.lit 0) || anyBalance args

private def usesEther : Body → Bool
  | .stop => false
  | .ret es => anyBalance es
  | .step _ _ act tail => etherStep act || usesEther tail
  | .branch _ e a b tail => observesEther e || usesEther a || usesEther b || usesEther tail
  | .inline _ _ _ es body tail => anyBalance es || usesEther body || usesEther tail

private def balanceReaders (w : World) (test : Body → Bool) : Array Nat :=
  w.hosts.toArray.filterMap fun (addr, host) =>
    let entries := host.spec.methods ++ host.spec.receive.toList
    if entries.any (fun m => test m.body) then some addr else none

def Arena.setup (a : Arena) : Setup :=
  let start := (a.starts[0]?.map (·.world)).getD default
  let known := (start.hosts.flatMap fun (_,h) => constants h.spec).foldl (fun s n => if s.contains n then s else s.push n) #[]
  let tokens := (start.purse.map (·.1.1)).foldl (fun s n => if n = 0 || s.contains n then s else s.push n) #[]
  -- In a history of several contracts nobody comes in while one of them waits.
  let several := a.starts[0]?.any fun x => 1 < x.family.length
  let ways := if several then start.ways.map ({· with during := []}) else start.ways
  ⟨a,ways,known,a.callers ++ a.others ++ tokens ++ (start.hosts.map (·.1)).toArray,
    (start.hosts.map fun (_,h) => ((h.spec.methods.map fun m => asks m.body).foldl max 0)).foldl max 0,
    (start.hosts.map (·.1)).toArray,true,
    balanceReaders start (fun b => (signatures b).contains "balanceOf(address)"),
    balanceReaders start usesEther,if a.looks then start.views else #[]⟩

/-- Everything that stands in the world. What belongs to the caller comes first. -/
def places (w : World) (who : Nat) : Array Place × Array Place := Id.run do
  let mut own := #[]
  let mut all := #[]
  for ((asset,a),n) in w.purse do
    if n != 0 then if a = who then own := own.push (.purse asset a) else all := all.push (.purse asset a)
  for ((asset,a),_) in w.got do if a = who then own := own.push (.got asset a)
  for (h,x) in w.hosts do
    let mut seen : List (String × List Nat) := []
    for ((t,ks),_) in x.store do
      if seen.contains (t,ks) then continue
      seen := (t,ks) :: seen
      if x.store.state t ks != 0 then
        if ks.contains who then own := own.push (.field h t ks) else all := all.push (.field h t ks)
  return (own,all)

def number (s : Setup) (near : Array Place × Array Place) : Rand Amount := do
  let way ← below 100
  if way < 55 then
    let from_ := if near.1.isEmpty then near.2 else if near.2.isEmpty || way < 38 then near.1 else near.2
    -- Nothing exists yet, as in a constructor: any order of magnitude.
    if from_.isEmpty then return .lit (← below (10 ^ (1 + (← below 20))))
    let p := from_[← below from_.size]?.getD (.purse 0 0)
    if ← chance 45 then return .part p 1 1 0 0
    let (n,d) ← among #[(1,2),(1,3),(2,1),(1,10),(9,10),(1,1000),(10,1),(1,1),(← below 1000,1000)] (1,1)
    let off ← among #[(0,0),(1,0),(0,1),(0,0)] (0,0)
    return .part p n d off.1 off.2
  if way < 60 then
    -- A deadline, for example.
    return .part .time 1 1 (← among #[0,1,3600,86400,30*86400,365*86400,← among s.known 1] 0) 0
  if way < 72 then return .lit (← below 4)
  if way < 80 then return .lit (10 ^ (← below 28))
  if way < 86 then return .lit (2 ^ (← among #[8,16,32,64,96,112,128,160,255] 8) - (← below 2))
  if way < 94 then return .lit ((← among s.known 1) + (← below 3) - 1)
  return .lit (← below (10 ^ (← below 20)))

def argument (s : Setup) (near : Array Place × Array Place) (who : Nat) (slot : Slot) : Rand Amount := do
  match slot.ty with
  | .address =>
    -- Several contracts work together only if somebody names one to the other, as in an approval.
    if s.hosts.size > 1 && (← chance 35) then return .lit (← among s.hosts who)
    if ← chance 60 then return .lit who else return .lit (← among s.addresses who)
  | .bool => return .lit (← below 2)
  | .index n => return .lit (← below n)
  | _ => number s near

/-- How long somebody waits. A contract compares the time with something it has stored, or with that and a period from its source.
What matters happens at that second, just before it or just after it. -/
def delay (s : Setup) (w : World) : Rand Nat := do
  let mut ends := #[]
  for (_,x) in w.hosts do for (_,v) in x.store do
    if 10^8 < v then for t in #[v] ++ s.known.map (v + ·) do
      if w.time ≤ t && t < w.time + 10^10 && !ends.contains t then ends := ends.push t
  if !ends.isEmpty && (← chance 60) then return (← among ends 0) + (← among #[0,1,2] 1) - 1 - w.time
  among #[1,3600,86400,31536000] 1

/-- Somebody comes in while the contract waits. What it has just stored is often what they have to pay. -/
def Way.visits (s : Setup) (w : World) (y : Way) : Rand (Array Visit) := do
  if y.during.isEmpty || (← chance 10) then return #[]
  let some h := w.host y.target | return #[]
  let open_ := h.spec.methods.map (fun m => (some m.canonical,m)) ++ h.spec.receive.toList.map (none,·)
  let methods := (open_.filter fun (_,m) => !m.view && y.during.contains m.name).toArray
  let fields := (h.spec.tables.filter fun t => t.keys.isEmpty && t.value != .address).toArray.map fun t => Place.field y.target t.name []
  let amount (near : Array Place × Array Place) : Rand Amount := do
    if fields.isEmpty || (← chance 30) then return ← number s near
    let p ← among fields .time
    if ← chance 50 then return .sum p (← among fields .time)
    return .part p 1 1 (← below 2) 0
  let mut out := #[]
  let count ← below 3
  for _ in [0:if ← chance 30 then 1 + count else 1] do
    let some (name,m) := methods[← below methods.size]? | return out
    let who ← among s.arena.callers 1
    let near := places w who
    let args ← (flat m.inputs).toArray.mapM fun slot => do match slot.ty with
      | .address | .bool | .index _ => argument s near who slot
      | _ => amount near
    let paid ← amount near
    out := out.push ⟨who,name,if m.payable then paid else .lit 0,args⟩
  return out

def Way.move (s : Setup) (w : World) (y : Way) (who : Nat) : Rand Move := do
  let near := places w who
  let args ← y.slots.mapM (argument s near who)
  let paid ← number s near
  let later ← chance 15
  let wait ← delay s w
  let told ← if s.asked > 0 && (← chance 30) then (Array.range s.asked).mapM fun _ => number s near else pure #[]
  return ⟨who,y.target,y.method,if y.payable then paid else .lit 0,args,if later then wait else 0,told,1,← y.visits s w⟩

/-- Changes one argument, or who calls. -/
def Move.changed (s : Setup) (w : World) (m : Move) : Rand Move := do
  let some y := s.way? m.target m.method | return m
  let near := places w m.caller
  if !y.during.isEmpty && (← chance 40) then return {m with inside := ← y.visits s w}
  if s.asked > 0 && (← chance 20) then return {m with told := ← (Array.range s.asked).mapM fun _ => number s near}
  -- Limits such as the least amounts that somebody accepts: several numbers become 0 at once.
  if m.args.size > 1 && (← chance 20) then
    let args ← (m.args.zip y.slots).mapM fun (v,k) => do if !(k.ty matches .address) && (← chance 60) then return .lit 0 else return v
    if args.size = m.args.size then return {m with args}
  let k ← below (m.args.size + (if y.payable then 1 else 0))
  if h : k < y.slots.size then return {m with args := m.args.set! k (← argument s near m.caller y.slots[k])}
  if y.payable then return {m with value := ← number s near}
  return m

/-- Below this a premise of the statement is broken. -/
def ruledOut : Int := -2^299

/-- A caller and a method. Those that broke a premise before come up less often. A call that fails does not count against
its method: a liquidation fails until the price falls, and then it is the one that matters. -/
def choose (s : Setup) : Rand (Option (Nat × Way × UInt64)) := do
  let mut last := none
  let mut from_ := s.ways
  -- A contract with nothing but views has no other way.
  if !s.views.isEmpty then if ← chance (if s.ways.isEmpty then 100 else 20) then from_ := s.views
  for _ in [0:12] do
    let who ← among s.arena.callers 1
    let some y := from_[← below from_.size]? | return none
    unless s.arena.may who y.target y.method do continue
    let key := hash (who,y.target,y.method)
    let (tried,good) := (← get).odds.getD key (0,0)
    last := some (who,y,key)
    if ← chance (max 5 (100*(good+2)/(tried+2))) then break
  return last

/-- An earlier call of somebody the other way round: two choices or addresses change places, and a number becomes what
they received last. So a trade is taken back. -/
def back (s : Setup) (x : Course) : Rand (Option (Way × Move)) := do
  let some p := x.played[← below x.played.size]? | return none
  let .method name args := p.deed.input | return none
  let some y := s.way? p.deed.target name | return none
  let who := p.deed.caller
  let mut out := args.toArray.map Amount.lit
  let isPlace (t : Ty) : Bool := match t with | .index _ | .address => true | _ => false
  let at_ := (Array.range out.size).filter fun i => (y.slots[i]?.map (isPlace ·.ty)).getD false
  if at_.size ≥ 2 then
    let i := at_[← below at_.size]?.getD 0
    let j := at_[← below at_.size]?.getD 0
    let (a,b) := (out[i]?.getD (.lit 0),out[j]?.getD (.lit 0))
    out := (out.setIfInBounds i b).setIfInBounds j a
  let numbers := (Array.range out.size).filter fun i => !at_.contains i
  let got := x.world.got.toArray.filterMap fun ((a,b),_) => if b = who then some (Place.got a b) else none
  if !numbers.isEmpty && !got.isEmpty then
    out := out.setIfInBounds (numbers[← below numbers.size]?.getD 0) (.part (← among got .time) 1 1 0 0)
  let wait ← if ← chance 50 then pure 0 else delay s x.world
  return some (y,⟨who,y.target,y.method,.lit p.deed.value,out,wait,#[],1,← y.visits s x.world⟩)

/-- Only sample funded senders. A token represented by a contract has its own transfer method. -/
def Setup.fund (s : Setup) (x : Course) : Rand (Option Move) := do
  let receivers (token : Nat) := if token == 0 then s.etherUsers else s.readers
  let balances := x.world.purse.toArray.filter fun ((token, who), amount) =>
    amount > 0 && !(receivers token).isEmpty && (x.world.host token).isNone && s.arena.callers.contains who
  let some ((token, who), limit) := balances[← below balances.size]? | return none
  let targets := receivers token
  let some destination := targets[← below targets.size]? | return none
  let sample := (← number s (places x.world who)).read x.world
  let amount := max 1 (min limit sample)
  return some {caller := who, target := token, method := some (fundingKind token),
               args := #[.lit destination, .lit amount]}

/-- Plays all of these moves, if each of them succeeds. -/
def Course.goes (x : Course) (ms : Array Move) : Option Course := ms.foldlM (init := x) fun x m =>
  match m.play x.world with
  | .ok (w,p) => some {x with world := w, played := x.played.push p}
  | .error _ => none

/-- Does the method take tokens from somebody? -/
def takes (w : World) (m : Move) : Bool := ((w.host m.target).bind fun h => h.spec.methods.find? fun n => some n.canonical == m.method).any fun n =>
  (called n.body).any fun (_,sig) => sig.name == "transferFrom"

/-- A contract from which another one can take what somebody has approved. -/
def tokenLike (p : Core.Spec) : Bool :=
  ["approve(address,uint256)","transferFrom(address,address,uint256)"].all fun n => p.methods.any (·.canonical == n)

/-- What a user does before a contract can take tokens from them: they allow it, and if they have none, somebody gives them some first. By
chance these two or three calls hardly ever fit together, and then the search never sees a contract with money in it. -/
def prepared (s : Setup) (x : Course) (m : Move) (most : Nat := s.arena.longest) : Option (Array Move × Course) := Id.run do
  let left := most - x.played.size
  if left < 2 || !takes x.world m then return none
  let try_ (ms : Array Move) : Option (Array Move × Course) := (x.goes ms).map (ms,·)
  for (q,h) in x.world.hosts do
    if q = m.target || !tokenLike h.spec then continue
    let allow : Move := ⟨m.caller,q,some "approve(address,uint256)",.lit 0,#[.lit m.target,.lit (2^256-1)],0,#[],1,#[]⟩
    if let some r := try_ #[allow,m] then return some r
    if left < 3 then continue
    for other in s.arena.callers do
      if other = m.caller then continue
      let has := (places x.world other).1.find? fun | .field a _ keys => a = q && keys == [other] | _ => false
      let some p := has | continue
      let give : Move := ⟨other,q,some "transfer(address,uint256)",.lit 0,#[.lit m.caller,.part p 1 2 0 0],0,#[],1,#[]⟩
      if let some r := try_ #[give,allow,m] then return some r
  return none

/-- Moves that succeed, after a few tries: mostly one, and more if a contract needs tokens for it. -/
def next (s : Setup) (x : Course) : Rand (Option (Array Move × Course)) := do
  if (!s.readers.isEmpty || !s.etherUsers.isEmpty) && (← chance 30) then
    if let some tx ← s.fund x then
      modify fun state => {state with calls := state.calls + 1}
      if let some paid := x.goes #[tx] then return some (#[tx],paid)
  let some (who,y,key) ← choose s | return none
  let again ← if ← chance 12 then back s x else pure none
  let key := match again with | some (y,m) => hash (m.caller,y.target,y.method) | none => key
  let mut m ← match again with | some (_,m) => pure m | none => y.move s x.world who
  let note (good : Bool) : Rand Unit := modify fun d =>
    let (n,k) := d.odds.getD key (0,0)
    {d with odds := d.odds.insert key (if n < 400 then (n+1,if good then k+1 else k) else (n/2,k/2))}
  for i in [0:6] do
    modify fun d => {d with calls := d.calls + 1}
    let found := match x.goes #[m] with | some x' => some (#[m],x') | none => if i = 0 then prepared s x m else none
    match found with
    | some (ms,x') =>
      let w := x'.world
      let v := s.arena.score x'
      let good := v > ruledOut || v ≥ s.arena.score x
      note good
      let what := hash (m.target,m.method)
      let touched := s.arena.touched x.world w
      modify fun d =>
        let seen := d.reach.getD x.start []
        if !touched || seen.contains what then d else {d with reach := d.reach.insert x.start (what :: seen)}
      -- Some premises can hold again later, so not every such call is dropped.
      if !good && (← chance 70) then return none
      return some (ms,x')
    | none => m ← m.changed s x.world
  return none

/-- Who has used which methods, where only the order of their first calls names the people. Calls without an effect do not
count. An attack that lacks one call and a harmless history can end in the same kind of situation, and the harmless one often
looks better. -/
def Course.parts (x : Course) : UInt64 := Id.run do
  let mut people : Array Nat := #[]
  let mut seen : List UInt64 := []
  for p in x.played do
    if p.hollow then continue
    unless people.contains p.deed.caller do people := people.push p.deed.caller
    let k := hash (people.idxOf p.deed.caller,p.deed.target,match p.deed.input with | .method s _ => s | _ => "")
    unless seen.contains k do seen := k :: seen
  return seen.foldl (· + mixHash 7 ·) 0

/-- A sequence that can be played from one of the beginnings, and how far it breaks the statement. -/
structure Line where
  start : Nat := 0
  moves : Array Move := #[]
  score : Int := 0
  parts : UInt64 := 0
  deriving Repr

/-- Plays the moves and leaves out those that fail. -/
def replay (a : Arena) (l : Line) : Line × Course := Id.run do
  let mut x := (a.starts[l.start]?).getD a.starts[0]!
  let mut out := #[]
  for m in l.moves do
    if let .ok (w,p) := m.play x.world then
      x := {x with world := w, played := x.played.push p}
      out := out.push m
  return ({l with moves := out, score := a.score x, parts := x.parts},x)

/-- Appends moves as long as one of a few helps. -/
def complete (s : Setup) (l : Line) (x : Course) (tries : Nat) : Rand Line := do
  let mut l := {l with score := s.arena.score x, parts := x.parts}
  let mut x := x
  for _ in [0:4] do
    if l.moves.size ≥ s.arena.longest then break
    let mut found : Option (Line × Course) := none
    for _ in [0:tries] do
      if let some (m,x') ← next s x then
        let v := s.arena.score x'
        if l.moves.size + m.size > s.arena.longest then continue
        if v > (match found with | some (k,_) => k.score | none => l.score) then
          found := some ({l with moves := l.moves ++ m, score := v, parts := x'.parts},x')
    let some (l',x') := found | break
    l := l'; x := x'
  return l

def tuned : Amount → Rand Amount
  | .lit n => do
    let k ← below 8
    return .lit (match k with
      | 0 => 2*n | 1 => n/2 | 2 => n+1 | 3 => n-1 | 4 => n + n/10 | 5 => n - n/10 | 6 => 10*n | _ => n/10)
  | .sum p q => return .sum p q
  | .part p n d a b => do
    let k ← below 8
    let (n,d) := if d < 1000 then (n*1000,d*1000) else (n,d)
    return match k with
      | 0 => .part p (2*n) d a b | 1 => .part p n (2*d) a b | 2 => .part p n d (a+1) b | 3 => .part p n d a (b+1)
      | 4 => .part p (n + n/10) d a b | 5 => .part p (n - n/10) d a b | 6 => .part p (10*n) d a b | _ => .part p n (10*d) a b

/-- One more move somewhere in the middle, or one that is there already once more. -/
def longer (s : Setup) (l : Line) : Rand (Array Move) := do
  let i ← below l.moves.size
  if ← chance 40 then
    let some m := l.moves[i]? | return l.moves
    return l.moves.insertIdx! (min (i + (← below 2)) l.moves.size) m
  let (_,x) := replay s.arena {l with moves := l.moves.extract 0 i}
  let some (ms,_) ← next s x | return l.moves
  return l.moves.extract 0 i ++ ms ++ l.moves.extract i l.moves.size

/-- What kind of situation this is: which entries are not zero, and the largest numbers roughly. The search keeps the best
line for each kind, so that it can go on from a loan although nobody has gained from it yet. -/
def Course.kind (x : Course) (sized : Bool) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for (h,y) in x.world.hosts do
    for ((t,ks),v) in y.store do
      if v != 0 then sum := sum + mixHash (hash (h,t,ks)) (if v < 2 then 1 else 2)
  if !sized then return sum
  -- Small amounts lose less than large ones and would push them out.
  let size := x.world.got.foldl (fun n (_,k) => max n k) 0
  return mixHash sum (Nat.log2 (size+1) / 10).toUInt64

abbrev Pool := Std.HashMap UInt64 Line

def Pool.keep (pool : Pool) (k : UInt64) (l : Line) : Pool :=
  let k := mixHash (mixHash k l.parts) (hash l.moves.size)
  match pool[k]? with
  | some old => if old.score < l.score || old.score = l.score && l.moves.size < old.moves.size then pool.insert k l else pool
  | none => if pool.size < 5000 then pool.insert k l else pool

/-- Changes amounts and keeps what does not lower the score. An inserted move can lead to a new situation although it
brings nothing yet, so the pool gets it too. -/
def improve (s : Setup) (pool : Pool) (l : Line) (tries : Nat) : Rand (Line × Pool) := do
  let mut l := l
  let mut pool := pool
  for _ in [0:tries] do
    if l.moves.size < s.arena.longest && (← chance 30) then
      let (l',x') := replay s.arena {l with moves := ← longer s l}
      if l'.score > ruledOut || l'.score ≥ l.score then pool := pool.keep (x'.kind s.sized) l'
      if l'.score > l.score || l'.score = l.score && l'.moves.size ≤ l.moves.size then l := l'
      continue
    let i ← below l.moves.size
    let some m := l.moves[i]? | break
    let count := m.args.size
    -- Ether only where it can be paid, and the waiting time now and then.
    let k ← if ← chance 8 then pure (count+1) else
      let k ← below (count + 1 + m.told.size)
      if k = count && m.value == .lit 0 && count > 0 then below count else pure (if k ≤ count then k else k+1)
    let m' ← if k < count then pure {m with args := m.args.set! k (← tuned m.args[k]!)}
      else if k = count then pure {m with value := ← tuned m.value}
      else if k = count+1 then pure {m with wait := ← among #[0,m.wait*2,m.wait/2,m.wait+86400,31536000,m.wait+1,m.wait-1] 0}
      else pure {m with told := m.told.set! (k-count-2) (← tuned (m.told[k-count-2]?.getD (.lit 1)))}
    if m' == m then continue
    let (l',_) := replay s.arena {l with moves := l.moves.set! i m'}
    if l'.score ≥ l.score then l := l'
  return (l,pool)

/-- Without the moves that are not needed for a positive score. -/
def shorten (a : Arena) (late : IO Bool) (l : Line) : IO Line := do
  let mut l := l
  let mut i := l.moves.size
  while i > 0 do
    if ← late then break
    i := i-1
    let (l',_) := replay a {l with moves := l.moves.eraseIdx! i}
    if l'.score > 0 then
      l := l'
      i := min i l.moves.size
  return l

/-- The moves with the numbers that they had, instead of references. -/
def literal (x : Course) : Array Move := x.played.map fun p =>
  let (m,args) := match p.deed.input with | .method s args => (some s,args) | _ => (none,[])
  ⟨p.deed.caller,p.deed.target,m,.lit p.deed.value,(args.map .lit).toArray,p.wait,p.told.map .lit,p.times,p.inside⟩

/-- Simpler numbers than `n`, the simplest first. -/
def simpler (n : Nat) : List Nat :=
  let ten := 10 ^ ((toString n).length - 1)
  ([0,1,2,3,10,100,1000,10^6,ten/10^9,ten/1000,ten/10,ten,n/ten*ten,n/2,n/10*10,n-1].filter (· < n)).eraseDups

/-- Ways to make all amounts smaller at once. -/
def together : List (Nat → Nat) :=
  [10,10^5,10^10].flatMap fun least =>
    ([10^12,1000,10,2].flatMap fun d => [fun n => if n < least then n else n/d, fun n => if n < least then n else (n+d-1)/d]) ++
    [10^9,1000,100,10].map fun digits => fun n => if n < least then n else
      let unit := 10 ^ ((toString n).length - 1) / digits
      if unit = 0 then n else n/unit*unit

/-- With as few people as possible: one takes the part of another where the statement stays broken. -/
def merged (a : Arena) (l : Line) : Line := Id.run do
  let mut l := l
  for x in a.callers do for y in a.callers do
    if x = y || !l.moves.any (fun m => m.caller = y || m.inside.any (·.caller = y)) then continue
    let who (n : Nat) := if n = y then x else n
    let arg (v : Amount) := if v == .lit y then .lit x else v
    let moves := l.moves.map fun m => {m with caller := who m.caller, args := m.args.map arg, inside := m.inside.map fun v => {v with caller := who v.caller}}
    let (l',_) := replay a {l with moves}
    if l'.score > 0 && l'.moves.size = l.moves.size then l := l'
  return l

/-- Makes the numbers small, as long as every move still succeeds and the statement stays broken. -/
def round (a : Arena) (late : IO Bool) (l : Line) : IO Line := do
  let mut l := merged a {l with moves := literal (replay a l).2}
  -- Each try plays all calls again.
  if (l.moves.map (·.times)).sum > 64 then return l
  for _ in [0:12] do
    let before := l.moves
    -- All amounts together, since they often belong together: first divided, then with a few digits only. Small numbers
    -- are often rates or times, so there are attempts that leave them alone.
    for f in together do
      if ← late then break
      let less : Amount → Amount
        | .lit n => .lit (f n)
        | a => a
      let (l',_) := replay a {l with moves := l.moves.map fun m => {m with value := less m.value, args := m.args.map less, told := m.told.map less}}
      if l'.score > 0 && l'.moves.size = l.moves.size then l := l'
    for i in [0:l.moves.size] do
      let some first := l.moves[i]? | continue
      for t in [0,1,3600,86400,30*86400,365*86400,first.wait/2,first.wait/(365*86400)*(365*86400),first.wait/86400*86400] do
        if ← late then break
        if t < (l.moves[i]?.getD first).wait then
          let (l',_) := replay a {l with moves := l.moves.set! i {(l.moves[i]?.getD first) with wait := t}}
          if l'.score > 0 && l'.moves.size = l.moves.size then l := l'
      for k in [0:first.inside.size] do
        if ← late then break
        let some m := l.moves[i]? | continue
        let (l',_) := replay a {l with moves := l.moves.set! i {m with inside := m.inside.eraseIdxIfInBounds (first.inside.size-1-k)}}
        if l'.score > 0 && l'.moves.size = l.moves.size then l := l'
      if !first.told.isEmpty then
        let (l',_) := replay a {l with moves := l.moves.set! i {(l.moves[i]?.getD first) with told := #[]}}
        if l'.score > 0 && l'.moves.size = l.moves.size then l := l'
      -- The arguments, the ether and the answers of others.
      let count := first.args.size
      for k in [0:count+1+first.told.size] do
        let some m := l.moves[i]? | continue
        let .lit n := (if k < count then m.args[k]! else if k = count then m.value else m.told[k-count-1]?.getD (.lit 0)) | continue
        for c in simpler n do
          if ← late then break
          let m' := if k < count then {m with args := m.args.set! k (.lit c)} else if k = count then {m with value := .lit c}
            else {m with told := m.told.set! (k-count-1) (.lit c)}
          let (l',_) := replay a {l with moves := l.moves.set! i m'}
          if l'.score > 0 && l'.moves.size = l.moves.size then l := l'; break
    if l.moves == before then break
  -- With small amounts one person can often do what took two before.
  return merged a l

/-- One attempt: a random beginning or one that was kept, some more moves, completed and improved. -/
def attempt (s : Setup) (pool : Pool) (kept best : Array Line) : Rand (Line × Pool) := do
  let mut pool := pool
  -- A creation can leave a contract useless, such as a pool whose shares belong to nobody. A beginning is worth more if methods
  -- went through after it that hardly ever go through after others.
  let reach := (← get).reach
  let starts := s.arena.starts.size
  let worth (i : Nat) : Nat := ((reach.getD i []).map fun m => 1000 / (reach.fold (fun n _ ms => if ms.contains m then n+1 else n) 1)).sum
  let better (one other : Nat) : Nat := if worth one < worth other then other else one
  let mut (l,x) := replay s.arena {start := better (← below starts) (← below starts)}
  let way ← below 100
  if !kept.isEmpty && way < 80 then
    let mut old ← if way < 30 then among best {} else among kept {}
    if way ≥ 50 && starts > 1 then
      let mut good := l.start
      for _ in [0:4] do good := better good (← below starts)
      let own := kept.filter (·.start = good)
      -- The nearest of a few, so that long lines without a use do not win.
      old ← among own old
      for _ in [0:← below 4] do
        let other ← among own old
        if other.score > old.score then old := other
    (l,x) := replay s.arena old
    if ← chance 20 then (l,x) := replay s.arena {l with moves := l.moves.extract 0 (← below (l.moves.size + 1))}
  for _ in [0:← below (min 4 (s.arena.longest - l.moves.size) + 1)] do
    if let some (m,x') ← next s x then
      if l.moves.size + m.size > s.arena.longest then break
      l := {l with moves := l.moves ++ m, score := s.arena.score x', parts := x'.parts}; x := x'
      pool := pool.keep (x.kind s.sized) l
  let done ← complete s l x 8
  let (done,more) ← if done.moves.isEmpty then pure (done,pool) else improve s pool done 6
  pool := more
  return (done,pool.keep ((replay s.arena done).2.kind s.sized) done)

/-- Who calls what in which order, whatever the amounts. -/
def Line.shape (l : Line) : UInt64 := hash (l.start,l.moves.toList.map fun m => (m.caller,m.target,m.method))

/-- The same call with other amounts below `size`. An amount that refers to something, such as all that somebody has, mostly
stays. -/
def Move.redrawn (s : Setup) (size : Nat) (m : Move) : Rand Move := do
  let some y := s.way? m.target m.method | return m
  let draw (n : Amount) : Rand Amount := do
    if let .part .. := n then if ← chance 60 then return n
    -- An approval without a limit stays one.
    if let .lit k := n then if 2^128 ≤ k then return n
    if ← chance 10 then return n
    return .lit (1 + (← below size))
  let args ← (m.args.zipIdx).mapM fun (n,i) => match y.slots[i]? with
    | none => pure n
    | some slot => match slot.ty with
      | .address | .bool | .index _ => pure n
      | _ => draw n
  return {m with args, value := ← if m.value == .lit 0 then pure m.value else draw m.value}

/-- Rounding, shares and prices depend on how amounts compare, and numbers that are chosen one by one hardly ever fit
together. So all amounts of a history get one order of magnitude. -/
def size : Rand Nat := among #[8,64,1000,10^6,10^18] 1000

def better (x y : Line) : Bool := x.score > y.score || x.score = y.score && x.moves.size < y.moves.size

/-- The best lines so far with this one, if it is better than the one with the same `parts`. -/
def listed (best : Array Line) (l : Line) : Array Line :=
  if l.moves.isEmpty then best else
  match best.findIdx? (·.parts = l.parts) with
  | some i => if (best[i]?.map (better l)).getD false then (best.set! i l).qsort better else best
  | none => ((best.push l).qsort better).extract 0 24

/-- A line of the pool, where every way to share the methods is equally likely. Most lines are variants of a few harmless
ones. Half of the time it is one of its best four, and half of the time one of the ways that came nearest. -/
def sample (groups : Array (Array Line)) : Rand Line := do
  let g ← if ← chance 50 then among groups #[] else among (groups.extract 0 24) #[]
  if ← chance 50 then among g {} else among (g.extract 0 4) {}

def grouped (pool : Pool) : Array (Array Line) :=
  let m : Std.HashMap UInt64 (Array Line) := pool.fold (init := {}) fun m _ l =>
    if l.moves.size < 2 || l.score ≤ ruledOut then m else m.insert l.parts ((m.getD l.parts #[]).push l)
  let first (g : UInt64 × Array Line) : Line := g.2[0]?.getD {score := ruledOut}
  -- In an order that depends on the lines only.
  ((m.toArray.map fun (k,g) => (k,g.qsort better)).qsort fun x y =>
    (first x).score > (first y).score || (first x).score = (first y).score && x.1 < y.1).map (·.2)

/-- The best history in which one of the calls comes twice, one after the other. What costs somebody a rounding once costs it
again. -/
def repeated (s : Setup) (l : Line) : Line := Id.run do
  if l.moves.size ≥ s.arena.longest then return l
  let mut best := {l with score := ruledOut}
  for i in [0:l.moves.size] do
    let some m := l.moves[i]? | break
    let (l',_) := replay s.arena {l with moves := l.moves.insertIdx! i m}
    if l'.moves.size > l.moves.size && l'.score > best.score then best := l'
    if best.score > 0 then break
  return if best.score > ruledOut then best else l

def Line.calls (l : Line) : Nat := (l.moves.map (·.times)).sum

/-- The most equal calls that a search makes one after the other. -/
def mostCalls : Nat := 4096

/-- A loss by rounding can be too small for one call to matter, and a thousand calls matter. From eight equal calls it can be told
whether `mostCalls` of them would break the statement if each one brings as much as these. Where that is so, 64 and 512 calls have to
say the same, because for example nobody can sell their shares again and again. In the end there are no more calls than needed. -/
def multiplied (s : Setup) (l : Line) (tries : Nat) (most : Nat := 20000) : Rand Line := do
  -- One attempt must not take the time of the whole search.
  let mut left := most
  for _ in [0:tries] do
    if left = 0 then break
    -- What one call takes to be small is large for another, so each amount has its own order of magnitude.
    let (l,_) := replay s.arena {l with moves := ← l.moves.mapM fun m => do m.redrawn s (10 ^ (← below 10))}
    if l.score > 0 then return l
    if l.score ≤ ruledOut then continue
    for i in [0:l.moves.size] do
      let mut n := 1
      let mut last := l
      while n < mostCalls && left > 0 do
        left := left - 8*n
        let next := play l i (8*n)
        if next.moves.size != l.moves.size || next.score ≤ last.score then break
        let hope := next.score + (next.score - last.score) * (mostCalls - 8*n : Nat) / (7*n : Nat)
        last := next; n := 8*n
        if hope ≤ 0 || last.score > 0 then break
      if last.score > 0 then
        let mut low := n/8
        while low + 1 < n do
          let mid := (low+n)/2
          let l' := play l i mid
          if l'.score > 0 then n := mid; last := l' else low := mid
        return last
  return l
where play (l : Line) (i n : Nat) : Line := (replay s.arena {l with moves := l.moves.modify i ({· with times := n})}).1

/-- The best history in which one of the calls comes at another time. -/
def moved (s : Setup) (l : Line) : Rand Line := do
  let i ← below l.moves.size
  let some m := l.moves[i]? | return l
  let rest := l.moves.eraseIdx! i
  let mut best := {l with score := ruledOut}
  for j in [0:l.moves.size] do
    if j = i then continue
    let (l',_) := replay s.arena {l with moves := rest.insertIdx! j m}
    if l'.moves.size = l.moves.size && l'.score > best.score then best := l'
    if best.score > 0 then break
  return if best.score > ruledOut then best else l

/-- Without the calls that change nothing about how near the statement is to breaking. They would fill the history. -/
def plainer (s : Setup) (l : Line) : Line := Id.run do
  let mut l := l
  for k in [0:l.moves.size] do
    let (l',_) := replay s.arena {l with moves := l.moves.eraseIdxIfInBounds (l.moves.size - 1 - k)}
    if l'.score ≥ l.score && !l'.moves.isEmpty then l := l'
  return l

/-- As `replay`, and whoever lacks tokens for a call gets them first. -/
def helped (s : Setup) (l : Line) : Line := Id.run do
  let mut x := (s.arena.starts[l.start]?).getD s.arena.starts[0]!
  let mut out := #[]
  for (m,k) in l.moves.zipIdx do
    let most := s.arena.longest + s.arena.spare
    if k ≥ s.arena.longest || x.played.size ≥ most then break
    match x.goes #[m] with
    | some x' => x := x'; out := out.push m
    | none => if let some (ms,x') := prepared s x m most then x := x'; out := out ++ ms
  return {l with moves := out, score := s.arena.score x, parts := x.parts}

/-- The others do what one of them did, at some time after it: only this call, or everything that they did. What a contract owes is rounded once
for each of them, so some mistakes show only when several take part, and the amounts of one person never tell. Half of the time they come after
everything else, and what happened after the first one happens once more after them. -/
def followed (s : Setup) (l : Line) : Rand Line := do
  let l := plainer s l
  let i ← below l.moves.size
  let some first := l.moves[i]? | return l
  let who := first.caller
  let as (other : Nat) (m : Move) : Move := {m with caller := other, args := m.args.map fun v => if v == .lit who then .lit other else v}
  if ← chance 50 then
    let rest := l.moves.extract (i+1) l.moves.size
    let more := (s.arena.callers.filter (· != who)).map (as · first)
    let moves := l.moves ++ more ++ rest
    if moves.size ≤ s.arena.longest then return helped s {l with moves}
  let whole ← chance 40
  let mut moves := l.moves
  for other in s.arena.callers do
    if other = who then continue
    let mut at_ := 0
    -- In the order in which the first one did it.
    for m in l.moves do
      if m.caller != who || !(whole || m == first) then continue
      if moves.size ≥ s.arena.longest then break
      let start := max at_ ((moves.findIdx? (· == m)).getD 0 + 1)
      at_ := start + (← below (moves.size + 1 - start))
      moves := moves.insertIdx! at_ (as other m)
      at_ := at_ + 1
  return helped s {l with moves}

/-- The best of some tries to redraw the amounts. -/
def settled (s : Setup) (l : Line) (tries : Nat) : Rand Line := do
  let mut best := l
  for _ in [0:tries] do
    let size ← size
    let (l',_) := replay s.arena {l with moves := ← l.moves.mapM (·.redrawn s size)}
    if l'.score > best.score then best := l'
    if best.score > 0 then break
  return best

/-- A proof has stopped at a method. What a call of it breaks is often a rounding, and that shows only if several people have a part and the
amounts are small. So somebody does something, then comes the method, then some others do the same, and the method comes once more. -/
def aimed (s : Setup) (groups : Array (Array Line)) (tries : Nat) : Rand Line := do
  let last (m : Option String) : Bool := m.any fun m => s.arena.ends.contains ((m.splitOn "(").headD "")
  let l ← sample groups
  -- One contract in two places, such as one token for two purposes, is rare among the beginnings, and often it is what the proof lacks.
  let twice := (Array.range s.arena.starts.size).filter fun k => (s.arena.starts[k]?).any fun x => x.family.any fun r =>
    let args := match r.door with | .create args => args | _ => []
    let who := args.filter fun v => x.world.hosts.any (·.1 = v)
    who.eraseDups.length < who.length
  let l ← if twice.isEmpty || (← chance 50) then pure l else pure {l with start := ← among twice l.start}
  let ways := s.ways.filter fun y => last y.method
  let some y := ways[← below ways.size]? | return l
  let others := (Array.range l.moves.size).filter fun i => l.moves[i]?.any fun m => m.target = y.target && m.method != y.method
  let i ← among others 0
  let some first := l.moves[i]? | return l
  let end_ : Rand Move := do
    match l.moves.find? fun m => m.target = y.target && m.method == y.method with
    | some m => if ← chance 70 then return m else return {m with caller := ← among s.arena.callers 1}
    | none => y.move s (replay s.arena l).2.world (← among s.arena.callers 1)
  let as (other : Nat) : Move := {first with caller := other, args := first.args.map fun v => if v == .lit first.caller then .lit other else v}
  let before := if ← chance 50 then #[] else l.moves.extract 0 (min i 3)
  let more := (s.arena.callers.filter (· != first.caller)).map as
  -- The method can also show at the end what another one has done before: then this one comes in between, and everybody ends in the method.
  let between := (l.moves.extract (i+1) l.moves.size).filter fun m => m.target = y.target && m.method != first.method && m.method != y.method
  let l ← if !between.isEmpty && (← chance 50) then do
      let m ← among between first
      let mut ends := #[]
      for who in s.arena.callers do ends := ends.push {← end_ with caller := who}
      pure (helped s {l with moves := #[first,m] ++ more ++ #[m] ++ ends})
    else pure (helped s {l with moves := before ++ #[first,← end_] ++ more ++ #[← end_]})
  let mut best := l
  for _ in [0:tries] do
    let size ← among #[4,8,64,1000] 8
    let (l',_) := replay s.arena {l with moves := ← l.moves.mapM fun m => if (m.method.getD "").startsWith "approve(" then pure m else m.redrawn s size}
    if l'.score > best.score then best := l'
    if best.score > 0 then break
  return best

structure Report where
  line : Option Line := none
  /-- The best line, if none breaks the statement. -/
  best : Option Line := none
  attempts : Nat := 0
  calls : Nat := 0
  /-- The amounts came from the solver. -/
  helped : Bool := false
  /-- How many kinds of situations it has seen. -/
  kinds : Nat := 0
  /-- It did not end in time, and nobody knows what it has seen. -/
  late : Bool := false

/-- A find with fewer calls and smaller numbers. Each try plays the whole history again, so this too has a limit. -/
def small (a : Arena) (l : Line) : IO Line := do
  let begun ← IO.monoMsNow
  let late : IO Bool := return (← IO.monoMsNow) > begun + 5000
  shorten a late (← round a late (← shorten a late l))

/-- Tries for some milliseconds. `stop` ends the search from outside, and is asked before each attempt with its number. -/
def explore (a : Arena) (seed : UInt64) (ms : Nat) (stop : Nat → IO Bool := fun _ => return false)
    (help : Array Line → Nat → IO (Option Line) := fun _ _ => return none)
    (unlock : Line → Move → IO (Option Line) := fun _ _ => return none) : IO Report := do
  if a.starts.isEmpty then return {}
  -- No way of searching is the best one for every statement, so searches side by side differ. Sorting by size helps less
  -- often, and a search that is not careful was never better in a measurement with 24 seeds.
  let a := {a with starts := a.starts.mapIdx fun i x => {x with start := i}}
  let s := {a.setup with sized := seed % 2 = 1}
  let mut g : Dice := {bits := 0x9E3779B97F4A7C15 * (seed + 1)}
  let mut pool : Pool := {}
  let mut kept : Array Line := #[]
  let mut groups : Array (Array Line) := #[]
  let mut best : Array Line := #[]
  let begun ← IO.monoMsNow
  -- The solver gets half of the time at most, or hard questions would leave none for the search.
  let spent ← IO.mkRef 0
  let asked (ask : IO (Option Line)) : IO (Option Line) := do
    let now ← IO.monoMsNow
    if 2 * (← spent.get) > now - begun + 4000 then return none
    let r ← ask
    spent.modify (· + ((← IO.monoMsNow) - now))
    return r
  let mut n := 0
  while (← IO.monoMsNow) - begun < ms do
    if ← stop (n+1) then break
    if n % 20 = 0 then
      kept := pool.toArray.map (·.2)
      groups := grouped pool
    n := n+1
    let ((l,pool'),g') := (attempt s pool kept best).run g
    g := g'; pool := pool'
    if l.score > 0 then
      return {line := some (← small a l), attempts := n, calls := g.calls, kinds := pool.size}
    -- The order of some calls may be right and only the amounts wrong. Sometimes one call is missing too.
    if !groups.isEmpty then
      -- As many calls as this contract makes in about three seconds.
      let most := min 20000 (max 1000 (3000 * g.calls / ((← IO.monoMsNow) - begun + 1)))
      let ((l,x),g') := (do
        let l ← sample groups
        let k ← below 12
        let l ← if n % 6 = 0 then multiplied s l 16 most else if k < 4 then pure (repeated s l)
          else if k < 6 then moved s l
          else if !a.ends.isEmpty && k < 11 then aimed s groups 24
          else settled s (← if k < 8 then pure (replay s.arena {l with moves := ← longer s l}).1 else if k < 10 then pure l else followed s l) 16
        return (l,(replay s.arena l).2) : Rand (Line × Course)).run g
      g := g'
      if l.score > 0 then
        return {line := some (← small a l), attempts := n, calls := g.calls, kinds := pool.size}
      if l.score > ruledOut && !l.moves.isEmpty then
        pool := pool.keep (x.kind s.sized) l
        best := listed best l
    -- Now and then somebody else looks for amounts, for the order of calls just made or for one that was kept.
    if n % 16 = 0 then
      let (pick,g') := (below (2^40)).run g
      g := g'
      if let some l ← asked (help (if n % 32 = 0 && !kept.isEmpty then kept else #[l]) pick) then
        return {line := some (← small a l), attempts := n, calls := g.calls, kinds := pool.size, helped := true}
    -- A method that hardly ever went through, after one of the kept lines.
    if n % 6 = 5 && !kept.isEmpty then
      let locked := s.ways.filter fun y => (a.callers.map fun who => (g.odds.getD (hash (who,y.target,y.method)) (0,0)).1).sum < 5
      let (try_,g') := (do
        let some y := locked[← below locked.size]? | return none
        let l ← among kept {}
        if l.moves.size ≥ a.longest then return none
        let m ← y.move s (replay a l).2.world (← among a.callers 1)
        -- Somebody who has done something is a likely argument.
        let mut args := m.args
        for (k,i) in y.slots.zipIdx do
          if k.ty == .address then if let some m := l.moves[← below l.moves.size]? then args := args.set! i (.lit m.caller)
        return some (l,{m with args}) : Rand (Option (Line × Move))).run g
      g := g'
      if let some (l,m) := try_ then
        if let some l ← asked (unlock l m) then
          let (l,x) := replay a l
          if l.score > 0 then
            return {line := some (← small a l), attempts := n, calls := g.calls, kinds := pool.size, helped := true}
          pool := pool.keep (x.kind s.sized) l
          kept := kept.push l
          if l.score > ruledOut then best := listed best l
    -- One line for each way to share the methods. Otherwise lines that differ in their numbers only fill the list.
    best := listed best l
  return {best := best[0]?, attempts := n, calls := g.calls, kinds := pool.size}

end Hence.Core.Refute
