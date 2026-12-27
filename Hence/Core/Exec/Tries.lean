import Hence.Core.Exec.Shown
import Hence.Core.Exec.Quick

/-! One successful call for each method.

The conditions of a method can contradict each other. Then every call reverts and the certificate is
still true. So the report shows a call that succeeds, or that none was found. The search belongs to
`hence build`. Finding none proves nothing. -/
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

/-- What the constructor has written into the code: each entry once. -/
def Package.fixed (P : Package) (j : State) : List Nat :=
  let code := j.ledger.code Sample.place
  let first := P.holes.foldl (init := []) fun hs h => if hs.any fun g => g.field == h.field && g.keys == h.keys && g.part == h.part then hs else hs ++ [h]
  first.map fun h => EVM.read h.bytes (code.drop h.start)

/-- What the fields hold, those in the storage and those in the code. -/
def Package.contents (P : Package) (j : State) : List Nat :=
  P.fields.map (j.ledger.state.current Sample.place) ++ P.fixed j

/-- Addresses that the fields name, perhaps next to other fields in the same word. -/
def Package.named (P : Package) (j : State) : List Nat :=
  let all := (P.contents j).flatMap fun w => if w = 0 then [] else (List.range 13).map fun k => (w >>> (8*k)) % 2^160
  (all.filter (2^16 ≤ ·)).eraseDups

/-- What the tables with one key say about these people, or about the first numbers. The addresses come first. -/
def Package.held (P : Package) (people : List Nat) (j : State) : List Nat × List Nat :=
  letI := Quick.hash
  let rows := P.spec.tables.flatMap fun t => (P.places.filter fun (name,p) => name == t.name && p.part == .whole).flatMap fun (_,p) =>
    match t.keys with
    | [key] => ((if key == .address then people else List.range 4).filter key.has).map fun k =>
        (t.value == .address,j.ledger.state.current Sample.place (P.layout.slot ⟨p.entry,[k],p.field⟩))
    | _ => []
  let (addresses,numbers) := (rows.filter (·.2 ≠ 0)).partition (·.1)
  ((addresses.map (·.2)).eraseDups,(numbers.map (·.2)).eraseDups)

/-- What the fields and the tables with one key hold, roughly: a small number itself, else only that there is something. A state
in which somebody has a debt is another one than the many before it, whatever the amounts are. -/
def Package.kind (P : Package) (people : List Nat) (j : State) : List Nat :=
  letI := Quick.hash
  let rough (n : Nat) := if n < 8 then n else 8
  (P.contents j).map rough ++
    P.spec.tables.flatMap fun t => (P.places.filter fun (name,p) => name == t.name && p.part == .whole).flatMap fun (_,p) =>
      match t.keys with
      | [key] => (((if key == .address then people else List.range 4).filter key.has).map fun k =>
          rough (j.ledger.state.current Sample.place (P.layout.slot ⟨p.entry,[k],p.field⟩))).eraseDups
      | _ => []

namespace Attempt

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
          width := p.width
          back := other 6 p.back q.back
          replies := if p.replies.length = q.replies.length then (p.replies.zip q.replies).zipIdx.map fun ((x,y),i) => other (i+40) x y
            else other 7 p.replies q.replies
          later := other 9 p.later q.later}
      | p,q => other 8 p q}

end Attempt

/-- The contract of the example `x`, and some that other arguments create. -/
def Package.starts (P : Package) (init : Bytes) (need : Nat) (x : Sample) (behind : State → State := id) : IO (List Stop) := do
  let all ← if P.spec.creation.inputs.isEmpty then pure [] else P.samples init need 100 (tries := 400)
  -- first one of each sort, since a deadline that has passed and one that lies ahead lead to different calls
  let sort (y : Sample) := (y.value == 0) :: y.args.flatMap fun n => [n < 8,n < 2^20,n < y.time,n ≤ y.time,n < 2*y.time,n < 2^120]
  let (first,rest) := (all.filter (· != x)).foldl (init := (([] : List Sample),([] : List Sample))) fun (first,rest) y =>
    if (x :: first).any (sort · == sort y) then (first,rest ++ [y]) else (first ++ [y],rest)
  return (x.origin P init need true behind :: ((first ++ rest).take 12).map (·.origin P init need false behind)).reduceOption

/-- For each method, and at last for plain ether, a call that succeeds, all states that the search has come to, and the number
of calls that it has tried. Every history begins with one of `starts`. Half of the calls of a method are new. The others change
a little the failed one that came furthest, since this one has passed the most conditions. That one also comes again after each
step of another method, and half of these steps begin in its state: a payment may need three approvals. A method that works is
called a few times more, to reach other states. After `idle` rounds that have found nothing new it is called more often, since
the others may need a state that nobody has reached so far. More states from the beginning would hide the few in which a rare
call succeeds. The search ends after as many further rounds with at least `20*idle` calls, after `most` calls, or after `work`
thousand heartbeats, since one call of code without a gas bound can take a second. All of this counts work
and no time, so the result is the same on every machine. Another `seed` gives other calls. Whoever changes these rules should
compare how often several seeds find the rare calls, since a single one says little. -/
def Package.trials (P : Package) (starts : List Stop) (tries : Nat := 100000) (idle : Nat := 800) (most : Nat := 100000)
    (seed : Nat := 0) (work : Nat := 2000000) : IO (List (Option Shown) × List Stop × Nat) := do
  let began ← IO.getNumHeartbeats
  let methods := (P.spec.methods.map (·,false) ++ P.spec.receive.toList.map (·,true)).toArray
  let find (name : String) := P.spec.methods.find? (·.canonical == name)
  let title (m : Spec.Method) (bare : Bool) := if bare then "receive()" else m.canonical
  let mut found : Array (Option Shown) := methods.map fun _ => none
  let constants := pushed ⟨P.runtime.toArray⟩
  let clock := P.runtime.contains 0x42
  -- a partner can call back, so its answer has to be long enough for every method
  let width := methods.foldl (fun n (m,_) => m.body.asks.foldl (fun n q => max n (Spec.flat q.outputs).length) n) 4
  let numbers := ([1,2,3,10,100,1000,10^6,10^12,10^18,10^24] ++ constants.flatMap fun n => [n,n+1,n-1]).eraseDups.toArray
  let users := [0xa11ce001,0xa11ce002]
  let known (x : Stop) : Stop × List Nat × List Nat :=
    let near := P.named x.state
    let given := (x.creation.map (·.args)).getD []
    let people := ((x.creation.getD {}).deployer.val :: given ++ near ++ users).eraseDups
    let (more,amounts) := P.held people x.state
    -- a record is found again only by the key that an earlier call has used
    let keys := (x.before.flatMap (·.args)).filter (!people.contains ·)
    (x,(near ++ more.filter (2^16 ≤ ·)).eraseDups,(amounts ++ keys).eraseDups)
  let mut states := (starts.map known).toArray
  -- the last state of each kind, with those at the beginning
  let mut kinds := (states.map fun (x,_,_) => P.kind users x.state).zipIdx
  let mut counts := methods.map fun _ => 0
  let mut far : Array (Option (Nat × (Stop × List Nat × List Nat) × Attempt)) := methods.map fun _ => none
  let mut fresher : Array (Option (Stop × List Nat × List Nat)) := methods.map fun _ => none
  let mut runs := 0
  let mut news := 0
  let mut fresh := 0
  for k in [0:tries] do
    if found.all (·.isSome) || (k > news + 2*idle && runs > fresh + 20*idle) || runs > most ||
        (← IO.getNumHeartbeats) - began > work*1000 then break
    for i in [0:methods.size] do
      let some (m,bare) := methods[i]? | continue
      -- a method that works already is only there to reach more states
      if found[i]!.isSome && (m.view || counts[i]! ≥ 4 + (k-news-idle)/10) then continue
      let s := seed * 2^30 + k * methods.size + i
      -- a step of somebody else may be all that the failed call needed, so it comes again after each one
      -- the simple calls of the first rounds come in any case
      let again := if found[i]!.isNone && k ≥ 5 then do return (← fresher[i]!,(← far[i]!).2.2) else none
      if k ≥ 5 then fresher := fresher.set! i none
      let hold := if found[i]!.isNone && k ≥ 5 && mixed s 600 % 2 = 0 then far[i]! else none
      -- and such steps begin where a failed call of another method came furthest
      let goals := far.toList.zipIdx.filterMap fun (x,n) => if found[n]!.isNone then x.map (·.2.1) else none
      let goal := if found[i]!.isSome && goals.length > 0 && mixed s 601 % 2 = 0 then goals[mixed s 602 % goals.length]? else none
      let some (state@(⟨creation,j,now,before⟩,near,amounts)) := (((again.map (·.1)).orElse fun _ => hold.map (·.2.1)).orElse fun _ => goal).orElse fun _ =>
        states[if k % 3 = 0 then states.size - 1 else if k % 3 = 1 then kinds[mixed s 1 % kinds.size]!.2 else mixed s 1 % states.size]? | continue
      let given := (creation.map (·.args)).getD []
      let people := ([(creation.getD {}).deployer.val] ++ given.filter (fun a => 2^16 ≤ a ∧ a < 2^160) ++ near ++ accounts constants ++ users).eraseDups.toArray
      let words := (P.contents j).filter (· ≠ 0)
      let pool := numbers ++ words.toArray
      -- what a contract stores is what it compares with
      let stored := (amounts ++ words).eraseDups
      let simple := [1,100,10^18,0,2][k]?
      let number (t : Nat) : Nat := simple.getD <|
        if clock && mixed s (t+90) % 4 = 0 then now + [0,1,86400,10^7,10^8][mixed s t % 5]!
        else if stored.length > 0 && mixed s (t+130) % 3 = 0 then stored[mixed s t % stored.length]?.getD 1
        else if mixed s (t+170) % 8 = 0 then 0 else pool[mixed s t % pool.size]!
      let senders := people.filter (· ≠ Sample.place.val)
      -- who has done something before has a deposit or a debt, so the next step is often his or about him
      let acted := (before.map (·.sender)).eraseDups.toArray
      let sender := if k ≥ 3 && acted.size > 0 && mixed s 700 % 3 = 0 then acted[mixed s 701 % acted.size]! else
        senders[if k < senders.size then k else mixed s 3 % senders.size]!
      -- the first calls name other people than the caller, so that a reader sees who is who
      let strangers := senders.filter (· ≠ sender)
      -- a sum of many numbers is as large as it has to be only if they are small or equal
      let same := mixed s 760 % 4 = 0
      let guess (m : Spec.Method) (t : Nat) := (Spec.flat m.inputs).mapIdx fun i slot =>
        let n := if slot.wire == .address then
            if k < 3 && strangers.size > 0 then strangers[i % strangers.size]!
            else if acted.size > 0 && mixed s (t+i+710) % 3 = 0 then acted[mixed s (t+i+800) % acted.size]!
            else people[mixed s (t+i) % people.size]! else
          match slot.ty.bound with
          | some n => if n ≤ 256 then mixed s (t+i) % n else number (if same then t else t+i)
          | none => number (if same then t else t+i)
        if slot.accepts n then n else if slot.accepts (n % 2) then n % 2 else 0
      let args := guess m 10
      -- sometimes the payment has to be one of the arguments or their sum
      let figures := ((Spec.flat m.inputs).zip args).filterMap fun (slot,n) => if slot.wire == .address || slot.ty.bound == some 2 then none else some n
      let paid := if figures.isEmpty || mixed s 750 % 8 ≠ 0 then number 4 else if mixed s 751 % 2 = 0 then figures.sum else
        figures[mixed s 752 % figures.length]?.getD 1
      -- a time that the contract has stored is one at which something begins or ends
      let moments := stored.filter fun w => now ≤ w && w < now + 10^9
      let later := if k ≥ 3 && moments.length > 0 && mixed s 720 % 2 = 0 then moments[mixed s 721 % moments.length]! + mixed s 722 % 2 else
        now + [0,1,86400,10^7,10^8][if k < 3 then k else mixed s 2 % 5]!
      let time := match P.clock with | none => later | some n => if later < 2^n then later else now
      let asks := m.body.asking > 0
      let questions := m.body.asks.foldl (fun out q => if out.any (·.canonical == q.canonical) then out else out ++ [q]) []
      let back := if k % 2 = 0 then none else do
        let (m,bare) ← methods[mixed s 6 % methods.size]?
        _root_.guard !m.view
        let args := guess m 50
        _root_.guard (Spec.accepts m.inputs args)
        return (title m bare,args,if m.payable then some (mixed s 7 % 2) else none)
      -- an address is often compared with the caller or with the contract itself
      let word := if questions.any fun q => (Spec.flat q.outputs).any (·.wire == .address) then [sender,Sample.place.val,1,people[mixed s 9 % people.size]!][k / 2 % 4]! else [1,10^18,0,10^6][mixed s 5 % 4]!
      -- or with a number that is stored, such as the hash of a secret
      let word := if stored.length > 0 && mixed s 740 % 4 = 0 then stored[mixed s 741 % stored.length]! else word
      -- or it is the time at which another contract has noted something, which no transfer answers
      let numeral := questions.any fun q => (Spec.flat q.outputs).any fun slot => slot.wire != .address && slot.ty.bound != some 2
      let word := if clock && numeral && mixed s 745 % 4 = 0 then time else word
      -- the bytes of a `bytes4` stand at the left end of the word
      let carried := fun (slot : Option Spec.Slot) (w : Nat) => match slot.map (·.wire) with
        | some (.bytes n) => Abi.Wire.word (.bytes n) (w % 2^(8*n))
        | _ => w
      let word := match (questions.flatMap fun q => Spec.flat q.outputs).find? (·.wire matches .bytes _) with
        | none => word
        | slot => carried slot (number 460)
      -- a method that asks for a number and for a success needs two words
      let replies := if questions.length < 2 || mixed s 400 % 4 = 0 then [] else questions.zipIdx.map fun (q,i) =>
        let slot := (Spec.flat q.outputs).head?
        (q.canonical,
          if slot.any (·.wire == .address) then [sender,Sample.place.val,1,people[mixed s (410+i) % people.size]!][mixed s (430+i) % 4]!
          else if slot.all (·.ty.bound == some 2) then (if mixed s (410+i) % 16 = 0 then 0 else 1)
          else if mixed s (430+i) % 3 = 0 then 0 else carried slot (number (450+i)))
      -- a balance after a transfer is another one than before, often by just the amount
      let reads := questions.filter fun q => q.view && ((Spec.flat q.outputs).head?.any fun slot => slot.wire != .address && slot.ty.bound != some 2)
      let moves := questions.filter (!·.view)
      let later := if mixed s 500 % 2 = 0 then none else do
        let q ← reads[mixed s 501 % reads.length]?
        let first ← moves[mixed s 502 % moves.length]?
        let old := ((replies.find? (·.1 == q.canonical)).map (·.2)).getD word
        _root_.guard (old ≠ Sample.place.val)
        let step := if mixed s 503 % 2 = 0 then args[mixed s 504 % args.length]?.getD 1 else number 505
        return (first.canonical,q.canonical,(old + step) % 2^256)
      let call : Attempt := {
        method := title m bare, args, time, sender
        value := if m.payable && k % 4 ≠ 3 then paid % (ether+1) else 0
        others := if asks then some {word, width, replies, later, back} else none}
      let call := match again,hold with
        | some (_,best),_ => {best with time := max best.time now}
        | none,some (_,_,best) => best.vary call fun i => mixed s (610+i)
        | none,none => call
      unless Spec.accepts m.inputs call.args do continue
      let others := (near ++ (given ++ call.args ++ constants).filter fun a => 2^16 ≤ a ∧ a < 2^160).eraseDups
      runs := runs + 1
      let seen : List Observation ← match call.run find P.block j others Quick.hash Quick.selector with
        | .ok (_,seen) => pure seen
        | .error used =>
          if found[i]!.isNone && (far[i]!.all (·.1 ≤ used)) then far := far.set! i (some (used,state,call))
          continue
      -- the report names those who were called, and the call has to succeed if nobody else is there
      let asked := Attempt.partners j others seen
      let call : Attempt := {call with others := if asked.isEmpty then none else call.others.map fun o => {o with places := asked}}
      let some (after,seen) := call.again P j now | continue
      if found[i]!.isNone then
        found := found.set! i (some {creation, call, before})
        news := k
        fresh := runs
      counts := counts.modify i (· + 1)
      unless m.view do
        if before.length < 12 then
          let next := known ⟨creation,after,call.time,before ++ [call]⟩
          let kind := P.kind (users ++ call.sender :: call.args) next.1.state
          kinds := match kinds.findIdx? (·.1 == kind) with
            | some n => kinds.set! n (kind,states.size)
            | none => kinds.push (kind,states.size)
          states := states.push next
          fresher := fresher.map fun _ => some next
      if let some (name,args,_) := call.others.bind (·.back) then
        -- the partner has called back, and that worked
        let some o := seen.find? fun o => o.frame.owner = Sample.place && o.exit.success && o.frame.data == calldata (find name) args Quick.selector | continue
        let some n := methods.findIdx? fun (m,bare) => title m bare == name | continue
        if found[n]!.isNone then
          let inner := {method := name, args, sender := o.frame.sender.val, value := o.frame.value, time := call.time, others := none}
          found := found.set! n (some {creation, call := inner, before := before ++ [call], inside := true})
          news := k
          fresh := runs
  return (found.toList,states.toList.map (·.1),runs)

/-- `trials`, and up to three times more with other calls as long as a method is missing. The rare calls need several steps in the
right order, and a search that has missed them early seldom finds them by going on. Another one often does. An example that is
found stays, so a further search takes time only where something is missing and never changes what a report shows already. The
second one always comes. The others start only as long as all together have taken less than `most` thousand heartbeats, because
no search finds a method that nobody can call. Heartbeats count the work and no time, so they are the same on every machine. -/
def Package.searched (P : Package) (starts : List Stop) (seed : Nat := 0) (most : Nat := 300000) :
    IO (List (Option Shown) × List Stop × Nat) := do
  let began ← IO.getNumHeartbeats
  let mut (rows,states,runs) ← P.trials starts (seed := seed)
  for n in [1:4] do
    if rows.all (·.isSome) || n > 1 && (← IO.getNumHeartbeats) - began ≥ most*1000 then break
    let (more,others,further) ← P.trials starts (seed := seed + n*2^20)
    rows := (rows.zip more).map fun (a,b) => a <|> b
    states := states ++ others
    runs := runs + further
  return (rows,states,runs)

/-- The contract after an upgrade by `who`, from the example `x` on. The first version may have done something before. -/
def Succession.starts (C : Succession) (init : Bytes) (need : Nat) (x : Sample) (who : World.Address) : IO (List Stop) := do
  let some start := x.origin C.base.whole init need true | return []
  let (_,old,_) ← C.old.trials [start]
  return (start :: old.reverse.take 12).filterMap fun s => do
    let call : Attempt := {method := C.sig, args := [site.val], sender := who.val, value := 0, time := s.time, others := none}
    return {s with state := ← C.upgraded s.state who, before := s.before ++ [call]}

end Hence.Core
