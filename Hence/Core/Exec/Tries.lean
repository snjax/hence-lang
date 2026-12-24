import Hence.Core.Exec.Example

/-! One successful call for each method.

The conditions of a method can contradict each other. Then every call reverts and the certificate is
still true. So the report shows a call that succeeds, or that none was found. The calls run on the
machine of the certificate, one after another from the creation in the report. No theorem depends on
them, and finding none proves nothing. -/
namespace Hence.Core
open EVM (Bytes)
open World.Execution Storage Sound

/-- The most calls to other contracts that one run of a block makes. Of two branches only one runs. -/
def Spec.Body.asking : Spec.Body → Nat
  | .stop | .ret _ => 0
  | .step _ _ s rest =>
    (match s with
      | .call .. | .send .. | .create .. => 1
      | _ => 0) + rest.asking
  | .branch _ _ yes no rest => max yes.asking no.asking + rest.asking
  | .inline _ _ _ _ body rest => body.asking + rest.asking

/-- The methods of other contracts that a block calls. -/
def Spec.Body.asks : Spec.Body → List Spec.Signature
  | .stop | .ret _ => []
  | .step _ _ s rest =>
    (match s with
      | .call _ m .. => [m]
      | _ => []) ++ rest.asks
  | .branch _ _ yes no rest => yes.asks ++ no.asks ++ rest.asks
  | .inline _ _ _ _ body rest => body.asks ++ rest.asks

/-- What a called contract does: it calls back, if `back` says so, and then answers. -/
structure Partner where
  /-- Every word of the answer. -/
  word : Nat
  /-- The methods that answer with another word. -/
  replies : List (String × Nat) := []
  /-- The method and its arguments. With `some n` it pays the ether that has just arrived and `n` wei more. -/
  back : Option (String × List Nat × Option Nat) := none
  /-- The addresses that were called. All of them do the same. -/
  places : List Nat := []
  deriving Repr, Inhabited

/-- One call in a transaction of its own. -/
structure Attempt where
  method : String
  args : List Nat
  sender : Nat
  value : Nat
  time : Nat
  /-- What every contract does that it calls. `none` if it calls nobody. -/
  others : Option Partner
  deriving Repr, Inhabited

/-- A state that a history has come to. -/
structure Stop where
  /-- `none` for the example of the report. -/
  creation : Option Sample
  state : State
  time : Nat
  /-- The calls since the creation. -/
  before : List Attempt := []

/-- A successful call and the calls before it. With `inside` it is the one that a partner makes during the last of them. -/
structure Shown where
  creation : Option Sample
  call : Attempt
  before : List Attempt
  inside : Bool := false
  deriving Repr, Inhabited

/-- The input of a call. Plain ether has no method. -/
private def calldata (m : Option Spec.Method) (args : List Nat) : Bytes :=
  match m with
  | some m => EVM.write 4 (EVM.methodID m.canonical) ++ Abi.encode m.inputs args
  | none => []

/-- The code of a partner. When it is called for the first time in a transaction, it calls back, and it reverts if this
fails. Then it returns its word four times. For each method with a word of its own it compares the selector and puts this
word in the place of the other one. -/
private def Partner.code (x : Partner) (method : String → Option Spec.Method) : Bytes :=
  let answer (start : Nat) := [0x7f] ++ EVM.write 32 x.word ++ (x.replies.zipIdx.flatMap fun ((m,w),i) =>
    [0x5f,0x35,0x60,0xe0,0x1c,0x63] ++ EVM.write 4 (EVM.methodID m) ++ [0x18,0x61] ++ EVM.write 2 (start+33+50*i+49) ++ [0x57,0x50,0x7f] ++
      EVM.write 32 w ++ [0x5b]) ++ [0x80,0x5f,0x52,0x80,0x60,0x20,0x52,0x80,0x60,0x40,0x52,0x60,0x60,0x52,0x60,0x80,0x5f,0xf3]
  match x.back with
  | none => answer 0
  | some (name,args,pays) =>
    let data := calldata (method name) args
    let store := (List.range ((data.length+31)/32)).flatMap fun i =>
      let part := (data.drop (32*i)).take 32
      [0x7f] ++ part ++ List.replicate (32 - part.length) 0 ++ [0x61] ++ EVM.write 2 (32*i) ++ [0x52]
    let ask := [0x60,0x01,0x5f,0x5d] ++ store ++ [0x5f,0x5f,0x61] ++ EVM.write 2 data.length ++ [0x5f] ++
      (match pays with | some n => [0x60] ++ EVM.write 1 n ++ [0x34,0x01] | none => [0x5f]) ++ [0x33,0x5a,0xf1]
    let there := EVM.write 2 (ask.length+13)
    [0x5f,0x5c,0x61] ++ there ++ [0x57] ++ ask ++ [0x61] ++ there ++ [0x57,0x5f,0x5f,0xfd,0x5b] ++ answer (ask.length+14)

/-- Addresses that the storage names, perhaps next to other fields in the same word. -/
def Package.named (P : Package) (j : State) : List Nat :=
  let words := P.fields.map (j.ledger.state.current Sample.place)
  let all := words.flatMap fun w => if w = 0 then [] else (List.range 13).map fun k => (w >>> (8*k)) % 2^160
  (all.filter (2^16 ≤ ·)).eraseDups

/-- What the tables with one key say about these people, or about the first numbers. The addresses come first. -/
def Package.held (P : Package) (people : List Nat) (j : State) : List Nat × List Nat :=
  letI := EVM.Hash.keccak
  let rows := P.spec.tables.flatMap fun t => (P.places.filter fun (name,p) => name == t.name && p.part == .whole).flatMap fun (_,p) =>
    match t.keys with
    | [key] => ((if key == .address then people else List.range 4).filter key.has).map fun k =>
        (t.value == .address,j.ledger.state.current Sample.place (P.layout.slot ⟨p.entry,[k],p.field⟩))
    | _ => []
  let (addresses,numbers) := (rows.filter (·.2 ≠ 0)).partition (·.1)
  ((addresses.map (·.2)).eraseDups,(numbers.map (·.2)).eraseDups)

namespace Attempt

/-- The world at the time of the call: the payment has arrived, and at `others` stands `code`. -/
private def world (a : Attempt) (j : State) (others : List Nat) (code : Bytes) : State :=
  let strange (x : World.Address) := x ≠ Sample.place && others.contains x.val && j.ledger.code x == []
  {j with
    ledger := {j.ledger with
      state := {j.ledger.state with
        timestamp := Fin.ofNat _ a.time
        transient := fun _ _ => 0}
      balance := fun x => if x = Sample.place then j.ledger.balance x + a.value else if strange x then 10^30 else j.ledger.balance x
      code := fun x => if strange x then code else j.ledger.code x}
    warm := fun _ => false
    warmSlot := fun _ _ => false}

/-- The state after the call and all calls that were made during it. If it fails, how far the contract came: the gas of its
own code and of its libraries, without that of the partners that it called. An exception takes all gas and so says nothing. -/
def run (a : Attempt) (method : String → Option Spec.Method) (gas : Nat) (j : State) (others : List Nat) : Except Nat (State × List Observation) :=
  letI := EVM.Hash.keccak
  let k := a.world j others ((a.others.map (·.code method)).getD [])
  match LocalCreate.run k ⟨Sample.place,Sample.place,Fin.ofNat _ a.sender,a.value,calldata (method a.method) a.args,gas,false⟩ with
  | some o => if o.exit.success then
      -- the code of others was only there for this call
      .ok ({o.pending with ledger := {o.pending.ledger with
        code := fun x => if x ≠ Sample.place && others.contains x.val then j.ledger.code x else o.pending.ledger.code x}},o.observed)
    else match o.exit with
      | .reverted _ => .error (gas - o.gasLeft - ((o.observed.filter fun c =>
          c.frame.sender = Sample.place && j.ledger.code c.frame.owner == []).map fun c => c.frame.gas - c.gasLeft).sum)
      | _ => .error 0
  | none => .error 0

/-- `a` with one argument changed, by a small step or to that of `b`, and seldom with other parts of `b`. `draw` gives random
numbers. -/
private def vary (a b : Attempt) (draw : Nat → Nat) : Attempt :=
  let seldom (i : Nat) := draw i % 6 = 0
  let other {α : Type} (i : Nat) (x y : α) := if seldom i then y else x
  { method := a.method
    args := (a.args.zip b.args).zipIdx.map fun ((x,y),i) =>
      if draw 0 % (a.args.length+1) = i then [y,1,x/2,2*x,x+1,x-1,y][draw 1 % 7]! else other (i+20) x y
    sender := other 2 a.sender b.sender
    value := other 3 a.value b.value
    time := other 4 a.time b.time
    others := match a.others,b.others with
      | some p,some q => some {
          word := other 5 p.word q.word
          back := other 6 p.back q.back
          replies := if p.replies.length = q.replies.length then (p.replies.zip q.replies).zipIdx.map fun ((x,y),i) => other (i+40) x y
            else other 7 p.replies q.replies}
      | p,q => other 8 p q}

end Attempt

/-- The contract that `x` creates. -/
def Sample.origin (x : Sample) (P : Package) (init : Bytes) (need : Nat) (known : Bool) : Option Stop :=
  let order := x.order P init need
  match birth (H := EVM.Hash.keccak) order (P.initcode init order) with
  | some (.created j) =>
    -- the contract asks its libraries, and somebody has put them at their addresses
    let code := fun a => match P.libraries.find? (·.place = a) with | some L => L.runtime | none => j.ledger.code a
    some {creation := if known then none else some x, state := {j with ledger := {j.ledger with code}}, time := x.time}
  | _ => none

/-- The contract of the example `x`, and some that other arguments create. -/
def Package.starts (P : Package) (init : Bytes) (need : Nat) (x : Sample) : IO (List Stop) := do
  let more ← if P.spec.creation.inputs.isEmpty then pure [] else P.samples init need 12 (tries := 200)
  return (x.origin P init need true :: (more.filter (· != x)).map (·.origin P init need false)).reduceOption

/-- For each method, and at last for plain ether, a call that succeeds, all states that the search has come to, and the number
of calls that it has tried. Every history begins with one of `starts`. Half of the calls of a method are new. The others change
a little the failed one that came furthest, since this one has passed the most conditions. A method that works is called a few
times more, to reach other states. After `idle` rounds that have found nothing new it is called more often, since the others may
need a state that nobody has reached so far. More states from the beginning would hide the few in which a rare call succeeds.
The search ends after as many further rounds, or after `most` calls. It counts calls and no time, so the result is the same on
every machine. -/
def Package.trials (P : Package) (starts : List Stop) (tries : Nat := 2000) (idle : Nat := 200) (most : Nat := 30000) :
    IO (List (Option Shown) × List Stop × Nat) := do
  let methods := (P.spec.methods.map (·,false) ++ P.spec.receive.toList.map (·,true)).toArray
  let find (name : String) := P.spec.methods.find? (·.canonical == name)
  let title (m : Spec.Method) (bare : Bool) := if bare then "receive()" else m.canonical
  let mut found : Array (Option Shown) := methods.map fun _ => none
  let constants := pushed ⟨P.runtime.toArray⟩
  let clock := P.runtime.contains 0x42
  -- a library is a part of the contract and not one of the others
  let own := Sample.place.val :: P.libraries.map (·.place.val)
  let numbers := ([1,2,3,10,100,1000,10^6,10^12,10^18,10^24] ++ constants.flatMap fun n => [n,n+1,n-1]).eraseDups.toArray
  let users := [0xa11ce001,0xa11ce002]
  let known (x : Stop) : Stop × List Nat × List Nat :=
    let near := P.named x.state
    let given := (x.creation.map (·.args)).getD []
    let (more,amounts) := P.held (((x.creation.getD {}).deployer.val :: given ++ near ++ users).eraseDups) x.state
    (x,(near ++ more.filter (2^16 ≤ ·)).eraseDups,amounts)
  let mut states := (starts.map known).toArray
  let mut counts := methods.map fun _ => 0
  let mut far : Array (Option (Nat × (Stop × List Nat × List Nat) × Attempt)) := methods.map fun _ => none
  let mut runs := 0
  let mut news := 0
  for k in [0:tries] do
    if found.all (·.isSome) || k > news + 2*idle || runs > most then break
    for i in [0:methods.size] do
      let some (m,bare) := methods[i]? | continue
      -- a method that works already is only there to reach more states
      if found[i]!.isSome && (m.view || counts[i]! ≥ 4 + (k-news-idle)/10) then continue
      let s := k * methods.size + i
      let hold := if found[i]!.isNone && mixed s 600 % 2 = 0 then far[i]! else none
      let some (state@(⟨creation,j,now,before⟩,near,amounts)) := (hold.map (·.2.1)).orElse fun _ =>
        states[if k % 3 = 0 then states.size - 1 else mixed s 1 % states.size]? | continue
      let given := (creation.map (·.args)).getD []
      let people := ([(creation.getD {}).deployer.val] ++ given.filter (fun a => 2^16 ≤ a ∧ a < 2^160) ++ near ++ users).eraseDups.toArray
      let words := (P.fields.map (j.ledger.state.current Sample.place)).filter (· ≠ 0)
      let pool := numbers ++ words.toArray
      let simple := [1,100,10^18,0,2][k]?
      let number (t : Nat) : Nat := simple.getD <|
        if clock && mixed s (t+90) % 4 = 0 then now + [0,1,86400,10^7,10^8][mixed s t % 5]!
        else if amounts.length > 0 && mixed s (t+130) % 3 = 0 then amounts[mixed s t % amounts.length]?.getD 1
        else if mixed s (t+170) % 8 = 0 then 0 else pool[mixed s t % pool.size]!
      let guess (m : Spec.Method) (t : Nat) := (Spec.flat m.inputs).mapIdx fun i slot =>
        let n := if slot.wire == .address then people[mixed s (t+i) % people.size]! else
          match slot.ty.bound with
          | some n => if n ≤ 256 then mixed s (t+i) % n else number (t+i)
          | none => number (t+i)
        if slot.accepts n then n else if slot.accepts (n % 2) then n % 2 else 0
      let args := guess m 10
      let later := now + [0,1,86400,10^7,10^8][if k < 3 then k else mixed s 2 % 5]!
      let time := match P.clock with | none => later | some n => if later < 2^n then later else now
      let asks := m.body.asking > 0
      let questions := m.body.asks.foldl (fun out q => if out.any (·.canonical == q.canonical) then out else out ++ [q]) []
      let back := if k % 2 = 0 then none else do
        let (m,bare) ← methods[mixed s 6 % methods.size]?
        _root_.guard !m.view
        let args := guess m 50
        _root_.guard (Spec.accepts m.inputs args)
        return (title m bare,args,if m.payable then some (mixed s 7 % 2) else none)
      let sender := people[if k < people.size then k else mixed s 3 % people.size]!
      -- an address is often compared with the caller or with the contract itself
      let word := if questions.any fun q => (Spec.flat q.outputs).any (·.wire == .address) then [sender,Sample.place.val,1,people[mixed s 9 % people.size]!][k / 2 % 4]! else [1,10^18,0,10^6][mixed s 5 % 4]!
      -- a method that asks for a number and for a success needs two words
      let replies := if questions.length < 2 || mixed s 400 % 4 = 0 then [] else questions.zipIdx.map fun (q,i) =>
        let slot := (Spec.flat q.outputs).head?
        (q.canonical,
          if slot.any (·.wire == .address) then [sender,Sample.place.val,1,people[mixed s (410+i) % people.size]!][mixed s (430+i) % 4]!
          else if slot.all (·.ty.bound == some 2) then (if mixed s (410+i) % 16 = 0 then 0 else 1)
          else if mixed s (430+i) % 3 = 0 then 0 else number (450+i))
      let call : Attempt := {
        method := title m bare, args, time, sender
        value := if m.payable && k % 4 ≠ 3 then number 4 else 0
        others := if asks then some {word, replies, back} else none}
      let call := match hold with
        | some (_,_,best) => best.vary call fun i => mixed s (610+i)
        | none => call
      unless Spec.accepts m.inputs call.args do continue
      let others := (near ++ (given ++ call.args ++ constants).filter fun a => 2^16 ≤ a ∧ a < 2^160).eraseDups
      runs := runs + 1
      let (after,seen) ← match call.run find P.block j others with
        | .ok x => pure x
        | .error used =>
          if found[i]!.isNone && (far[i]!.all (·.1 ≤ used)) then far := far.set! i (some (used,state,call))
          continue
      let asked := (seen.map (·.frame.owner.val)).filter (!own.contains ·) |>.eraseDups
      let call := {call with others := if asked.isEmpty then none else call.others.map ({· with places := asked})}
      if found[i]!.isNone then
        found := found.set! i (some {creation, call, before})
        news := k
      counts := counts.modify i (· + 1)
      unless m.view do
        if before.length < 12 then states := states.push (known ⟨creation,after,call.time,before ++ [call]⟩)
      if let some (name,args,_) := call.others.bind (·.back) then
        -- the partner has called back, and that worked
        let some o := seen.find? fun o => o.frame.owner = Sample.place && o.exit.success && o.frame.data == calldata (find name) args | continue
        let some n := methods.findIdx? fun (m,bare) => title m bare == name | continue
        if found[n]!.isNone then
          let inner := {method := name, args, sender := o.frame.sender.val, value := o.frame.value, time := call.time, others := none}
          found := found.set! n (some {creation, call := inner, before := before ++ [call], inside := true})
          news := k
  return (found.toList,states.toList.map (·.1),runs)

/-- The contract after an upgrade by `who`, from the example `x` on. The first version may have done something before. -/
def Succession.starts (C : Succession) (init : Bytes) (need : Nat) (x : Sample) (who : World.Address) : IO (List Stop) := do
  let some start := x.origin C.base.whole init need true | return []
  let (_,old,_) ← C.old.trials [start]
  return (start :: old.reverse.take 12).filterMap fun s => do
    let i := C.request s.state who
    let o ← World.Execution.run (H := EVM.Hash.keccak) i.world i.frame
    let call : Attempt := {method := C.sig, args := [site.val], sender := who.val, value := 0, time := s.time, others := none}
    if o.exit.success then some {s with state := o.pending, before := s.before ++ [call]} else none

end Hence.Core
