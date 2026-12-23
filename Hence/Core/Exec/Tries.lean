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

/-- What a called contract does: it calls back, if `back` says so, and then answers. -/
structure Partner where
  /-- Every word of the answer. -/
  word : Nat
  /-- The method and its arguments. With `some n` it pays the ether that has just arrived and `n` wei more. -/
  back : Option (String × List Nat × Option Nat) := none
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
fails. Then it returns its word four times. -/
private def Partner.code (x : Partner) (method : String → Option Spec.Method) : Bytes :=
  let answer := [0x7f] ++ EVM.write 32 x.word ++ [0x80,0x5f,0x52,0x80,0x60,0x20,0x52,0x80,0x60,0x40,0x52,0x60,0x60,0x52,0x60,0x80,0x5f,0xf3]
  match x.back with
  | none => answer
  | some (name,args,pays) =>
    let data := calldata (method name) args
    let store := (List.range ((data.length+31)/32)).flatMap fun i =>
      let part := (data.drop (32*i)).take 32
      [0x7f] ++ part ++ List.replicate (32 - part.length) 0 ++ [0x61] ++ EVM.write 2 (32*i) ++ [0x52]
    let ask := [0x60,0x01,0x5f,0x5d] ++ store ++ [0x5f,0x5f,0x61] ++ EVM.write 2 data.length ++ [0x5f] ++
      (match pays with | some n => [0x60] ++ EVM.write 1 n ++ [0x34,0x01] | none => [0x5f]) ++ [0x33,0x5a,0xf1]
    let there := EVM.write 2 (ask.length+13)
    [0x5f,0x5c,0x61] ++ there ++ [0x57] ++ ask ++ [0x61] ++ there ++ [0x57,0x5f,0x5f,0xfd,0x5b] ++ answer

/-- Addresses that the storage names, perhaps next to other fields in the same word. -/
def named (j : State) : List Nat :=
  let words := (List.range 32).map (j.ledger.state.current Sample.place)
  let all := words.flatMap fun w => if w = 0 then [] else (List.range 13).map fun k => (w >>> (8*k)) % 2^160
  (all.filter (2^16 ≤ ·)).eraseDups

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

/-- The state after the call, if it succeeds, and all calls that were made during it. -/
def run (a : Attempt) (method : String → Option Spec.Method) (gas : Nat) (j : State) (others : List Nat) : Option (State × List Observation) :=
  letI := EVM.Hash.keccak
  let k := a.world j others ((a.others.map (·.code method)).getD [])
  match LocalCreate.run k ⟨Sample.place,Sample.place,Fin.ofNat _ a.sender,a.value,calldata (method a.method) a.args,gas,false⟩ with
  | some o => if o.exit.success then
      -- the code of others was only there for this call
      some ({o.pending with ledger := {o.pending.ledger with
        code := fun x => if x ≠ Sample.place && others.contains x.val then j.ledger.code x else o.pending.ledger.code x}},o.observed)
    else none
  | none => none

end Attempt

/-- The contract that `x` creates. -/
def Sample.origin (x : Sample) (P : Package) (init : Bytes) (need : Nat) (known : Bool) : Option Stop :=
  let order := x.order P init need
  match birth (H := EVM.Hash.keccak) order (P.initcode init order) with
  | some (.created j) => some {creation := if known then none else some x, state := j, time := x.time}
  | _ => none

/-- The contract of the example `x`, and some that other arguments create. -/
def Package.starts (P : Package) (init : Bytes) (need : Nat) (x : Sample) : IO (List Stop) := do
  let more ← if P.spec.creation.inputs.isEmpty then pure [] else P.samples init need 12 (tries := 200) (seconds := 60)
  return (x.origin P init need true :: (more.filter (· != x)).map (·.origin P init need false)).reduceOption

/-- For each method, and at last for plain ether, a call that succeeds, and all states that the search has come to. Every
history begins with one of `starts`. The search ends when `idle` rounds have found nothing new. So it finds the same on every machine, unless one needs
all the `seconds`. -/
def Package.trials (P : Package) (starts : List Stop) (tries : Nat := 300) (idle : Nat := 40) (seconds : Nat := 300) :
    IO (List (Option Shown) × List Stop) := do
  let methods := (P.spec.methods.map (·,false) ++ P.spec.receive.toList.map (·,true)).toArray
  let find (name : String) := P.spec.methods.find? (·.canonical == name)
  let title (m : Spec.Method) (bare : Bool) := if bare then "receive()" else m.canonical
  let mut found : Array (Option Shown) := methods.map fun _ => none
  let constants := pushed ⟨P.runtime.toArray⟩
  let clock := P.runtime.contains 0x42
  let numbers := ([1,2,3,10,100,1000,10^6,10^12,10^18,10^24] ++ constants.flatMap fun n => [n,n+1,n-1]).eraseDups.toArray
  let users := [0xa11ce001,0xa11ce002]
  let mut states := starts.toArray
  let mut counts := methods.map fun _ => 0
  let stop := (← IO.monoMsNow) + 1000 * seconds
  let mix (k i : Nat) : Nat := (k * 2654435761 + i * 40503 + k * k * 97 + i * i * 7919 + 12345) % 4294967291
  let mut news := 0
  for k in [0:tries] do
    if found.all (·.isSome) || k > news + idle || (← IO.monoMsNow) > stop then break
    for i in [0:methods.size] do
      let some (m,bare) := methods[i]? | continue
      -- a method that works already is only there to reach more states
      if found[i]!.isSome && (m.view || counts[i]! ≥ 4) then continue
      let s := k * methods.size + i
      let some ⟨creation,j,now,before⟩ := states[if k % 3 = 0 then states.size - 1 else mix s 1 % states.size]? | continue
      let given := (creation.map (·.args)).getD []
      let near := named j
      let people := ([(creation.getD {}).deployer.val] ++ given.filter (fun a => 2^16 ≤ a ∧ a < 2^160) ++ near ++ users).eraseDups.toArray
      let words := ((List.range 8).map (j.ledger.state.current Sample.place)).filter (· ≠ 0)
      let pool := numbers ++ words.toArray
      let simple := [1,100,10^18,0,2][k]?
      let number (t : Nat) : Nat := simple.getD <|
        if clock && mix s (t+90) % 4 = 0 then now + [0,1,86400,10^7,10^8][mix s t % 5]! else pool[mix s t % pool.size]!
      let guess (m : Spec.Method) (t : Nat) := (Spec.flat m.inputs).mapIdx fun i slot =>
        let n := if slot.wire == .address then people[mix s (t+i) % people.size]! else number (t+i)
        if slot.accepts n then n else if slot.accepts (n % 2) then n % 2 else 0
      let args := guess m 10
      let later := now + [0,1,86400,10^7,10^8][if k < 3 then k else mix s 2 % 5]!
      let time := match P.clock with | none => later | some n => if later < 2^n then later else now
      let asks := m.body.asking > 0
      let back := if k % 2 = 0 then none else do
        let (m,bare) ← methods[mix s 6 % methods.size]?
        _root_.guard !m.view
        let args := guess m 50
        _root_.guard (Spec.accepts m.inputs args)
        return (title m bare,args,if m.payable then some (mix s 7 % 2) else none)
      let call : Attempt := {
        method := title m bare, args, time
        sender := people[if k < people.size then k else mix s 3 % people.size]!
        value := if m.payable && k % 4 ≠ 3 then number 4 else 0
        others := if asks then some {word := [1,10^18,0,10^6][mix s 5 % 4]!, back} else none}
      unless Spec.accepts m.inputs args do continue
      let others := (near ++ (given ++ args ++ constants).filter fun a => 2^16 ≤ a ∧ a < 2^160).eraseDups
      let some (after,seen) := call.run find P.block j others | continue
      let call := if seen.isEmpty then {call with others := none} else call
      if found[i]!.isNone then
        found := found.set! i (some {creation, call, before})
        news := k
      counts := counts.modify i (· + 1)
      unless m.view do
        if before.length < 12 then states := states.push ⟨creation,after,time,before ++ [call]⟩
      if let some (name,args,_) := call.others.bind (·.back) then
        -- the partner has called back, and that worked
        let some o := seen.find? fun o => o.frame.owner = Sample.place && o.exit.success && o.frame.data == calldata (find name) args | continue
        let some n := methods.findIdx? fun (m,bare) => title m bare == name | continue
        if found[n]!.isNone then
          let inner := {method := name, args, sender := o.frame.sender.val, value := o.frame.value, time, others := none}
          found := found.set! n (some {creation, call := inner, before := before ++ [call], inside := true})
          news := k
  return (found.toList,states.toList)

/-- The contract after an upgrade by `who`, from the example `x` on. The first version may have done something before. -/
def Succession.starts (C : Succession) (init : Bytes) (need : Nat) (x : Sample) (who : World.Address) : IO (List Stop) := do
  let some start := x.origin C.base.whole init need true | return []
  let (_,old) ← C.old.trials [start]
  return (start :: old.reverse.take 12).filterMap fun s => do
    let i := C.request s.state who
    let o ← World.Execution.run (H := EVM.Hash.keccak) i.world i.frame
    let call : Attempt := {method := C.sig, args := [site.val], sender := who.val, value := 0, time := s.time, others := none}
    if o.exit.success then some {s with state := o.pending, before := s.before ++ [call]} else none

end Hence.Core
