import Hence.Core.Exec.Example

/-! Calls that a report shows, and how to run them again.

`hence build` searches one successful call for each method and keeps it in the package. `hence verify` does not search. It
runs these calls once more on the machine of the certificate, from the creation on, and leaves out each one that does not do
what it says. So nobody has to trust the file that they come from. No theorem depends on them. -/
namespace Hence.Core
open EVM (Bytes modulus)
open World.Execution Storage Sound
open Lean (Json)

/-- What a called contract does: it calls back, if `back` says so, and then answers. -/
structure Partner where
  /-- Every word of the answer. -/
  word : Nat
  /-- How many words it has. An answer that is longer than expected is fine, and one that is shorter makes the call fail. -/
  width : Nat := 4
  /-- The methods that answer with another word. -/
  replies : List (String × Nat) := []
  /-- After a call of the first method in the same transaction, the second one answers this word. A contract that compares its
  balance before and after a transfer needs two answers. -/
  later : Option (String × String × Nat) := none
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

/-- The input of a call. Plain ether has no method. `id` gives the selectors. -/
def calldata (m : Option Spec.Method) (args : List Nat) (id : String → Nat := EVM.methodID) : Bytes :=
  match m with
  | some m => EVM.write 4 (id m.canonical) ++ Abi.encode m.inputs args
  | none => []

/-- The code of a partner. When it is called for the first time in a transaction, it calls back, and it reverts if this
fails. Then it returns its word `width` times. For each method with a word of its own it compares the selector and puts this
word in the place of the other one. Slot 1 of its transient storage says that the first method of `later` was called. -/
private def Partner.code (x : Partner) (method : String → Option Spec.Method) (id : String → Nat := EVM.methodID) : Bytes :=
  let size (n : Nat) : Bytes := if n = 0 then [0x5f] else if n < 256 then [0x60] ++ EVM.write 1 n else [0x61] ++ EVM.write 2 n
  let differs (m : String) := [0x5f,0x35,0x60,0xe0,0x1c,0x63] ++ EVM.write 4 (id m) ++ [0x18]
  let answer (start : Nat) := [0x7f] ++ EVM.write 32 x.word ++ (x.replies.zipIdx.flatMap fun ((m,w),i) =>
    differs m ++ [0x61] ++ EVM.write 2 (start+33+50*i+49) ++ [0x57,0x50,0x7f] ++ EVM.write 32 w ++ [0x5b]) ++
    (match x.later with
      | none => []
      | some (first,m,w) =>
        let at_ := start+33+50*x.replies.length
        differs first ++ [0x61] ++ EVM.write 2 (at_+20) ++ [0x57,0x60,0x01,0x60,0x01,0x5d,0x5b] ++
          differs m ++ [0x60,0x01,0x5c,0x15,0x17,0x61] ++ EVM.write 2 (at_+75) ++ [0x57,0x50,0x7f] ++ EVM.write 32 w ++ [0x5b]) ++
      ((List.range x.width).flatMap fun i => (if i+1 < x.width then [0x80] else []) ++ size (32*i) ++ [0x52]) ++ size (32*x.width) ++ [0x5f,0xf3]
  match x.back with
  | none => answer 0
  | some (name,args,pays) =>
    let data := calldata (method name) args id
    let store := (List.range ((data.length+31)/32)).flatMap fun i =>
      let part := (data.drop (32*i)).take 32
      [0x7f] ++ part ++ List.replicate (32 - part.length) 0 ++ [0x61] ++ EVM.write 2 (32*i) ++ [0x52]
    let ask := [0x60,0x01,0x5f,0x5d] ++ store ++ [0x5f,0x5f,0x61] ++ EVM.write 2 data.length ++ [0x5f] ++
      (match pays with | some n => [0x60] ++ EVM.write 1 n ++ [0x34,0x01] | none => [0x5f]) ++ [0x33,0x5a,0xf1]
    let there := EVM.write 2 (ask.length+13)
    [0x5f,0x5c,0x61] ++ there ++ [0x57] ++ ask ++ [0x61] ++ there ++ [0x57,0x5f,0x5f,0xfd,0x5b] ++ answer (ask.length+14)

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
own code and of its libraries, without that of the partners that it called. An exception takes all gas and so says nothing. Only
the search gives another hash and other selectors. -/
def run (a : Attempt) (method : String → Option Spec.Method) (gas : Nat) (j : State) (others : List Nat)
    (hash : EVM.Hash := EVM.Hash.keccak) (id : String → Nat := EVM.methodID) : Except Nat (State × List Observation) :=
  letI := hash
  let k := a.world j others ((a.others.map (·.code method id)).getD [])
  match LocalCreate.run k ⟨Sample.place,Sample.place,Fin.ofNat _ a.sender,a.value,calldata (method a.method) a.args id,gas,false⟩ with
  | some o => if o.exit.success then
      -- the code of others was only there for this call
      .ok ({o.pending with ledger := {o.pending.ledger with
        code := fun x => if x ≠ Sample.place && others.contains x.val then j.ledger.code x else o.pending.ledger.code x}},o.observed)
    else match o.exit with
      | .reverted _ => .error (gas - o.gasLeft - ((o.observed.filter fun c =>
          c.frame.sender = Sample.place && j.ledger.code c.frame.owner == []).map fun c => c.frame.gas - c.gasLeft).sum)
      | _ => .error 0
  | none => .error 0

/-- Those of `others` that were called and had no code of their own, in the order of their first call. -/
def partners (j : State) (others : List Nat) (seen : List Observation) : List Nat :=
  ((seen.map (·.frame.owner.val)).filter fun x => others.contains x && x ≠ Sample.place.val && j.ledger.code (Fin.ofNat _ x) == []).eraseDups

end Attempt

/-- The inputs of the method with this name. Plain ether has none. -/
def Package.inputs? (P : Package) (name : String) : Option (List Spec.Slot) :=
  match P.spec.methods.find? (·.canonical == name) with
  | some m => some m.inputs
  | none => if name == "receive()" && P.spec.receive.isSome then some [] else none

def Package.takes (P : Package) (name : String) (args : List Nat) : Bool := (P.inputs? name).any (Spec.accepts · args)

/-- Every number is what it stands for: an address, a time that the contract can see, a payment that somebody can make, a word. -/
def Attempt.sane (a : Attempt) (P : Package) (now : Nat) : Bool :=
  P.takes a.method a.args && now ≤ a.time && a.time < 2^64 && P.clock.all (a.time < 2^·) && a.value ≤ ether &&
  a.sender < 2^160 && a.sender ≠ Sample.place.val &&
  a.others.all fun o =>
    o.word < modulus && 0 < o.width && o.width ≤ 1024 && o.replies.all (·.2 < modulus) && o.later.all (·.2.2 < modulus) && !o.places.isEmpty && o.places.all (fun x => 2^16 ≤ x && x < 2^160) &&
    o.back.all (fun (m,args,pays) => P.takes m args && pays.all (· < 2^8)) &&
    (o.code fun name => P.spec.methods.find? (·.canonical == name)).length ≤ 24576

/-- What the call does after `now`, if it succeeds and if exactly those are called for whom it says what they do. -/
def Attempt.again (a : Attempt) (P : Package) (j : State) (now : Nat) : Option (State × List Observation) := do
  guard (a.sane P now)
  let places := (a.others.map (·.places)).getD []
  let .ok (k,seen) := a.run (fun name => P.spec.methods.find? (·.canonical == name)) P.block j places | none
  guard (Attempt.partners j places seen == places)
  return (k,seen)

/-- The contract that `x` creates. Its world is then `behind`: what others put there, if the contract needs it. -/
def Sample.origin (x : Sample) (P : Package) (init : Bytes) (need : Nat) (known : Bool) (behind : State → State := id) : Option Stop :=
  let order := x.order P init need
  match birth (H := EVM.Hash.keccak) order (P.initcode init order) with
  | some (.created j) =>
    -- the contract asks its libraries, and somebody has put them at their addresses
    let code := fun a => match P.libraries.find? (·.place = a) with | some L => L.runtime | none => j.ledger.code a
    some {creation := if known then none else some x, state := behind {j with ledger := {j.ledger with code}}, time := x.time}
  | _ => none

/-- The contract after an upgrade by `who`. -/
def Succession.upgraded (C : Succession) (j : State) (who : World.Address) : Option State := do
  let i := C.request j who
  let o ← World.Execution.run (H := EVM.Hash.keccak) i.world i.frame
  guard o.exit.success
  return o.pending

/-- The state after the calls `before`, the time and what the last of them called. While `C` is given, the first version runs,
and one of the calls has to replace it. -/
private def Package.follow (P : Package) (C : Option Succession) (j : State) (now : Nat) (seen : List Observation) :
    List Attempt → Option (State × Nat × List Observation)
  | [] => if C.isNone then some (j,now,seen) else none
  | a :: rest => match C with
    | none => do
      let (k,seen) ← a.again P j now
      P.follow none k a.time seen rest
    | some c =>
      if a.method = c.sig then do
        _root_.guard (a.args = [Succession.site.val] && a.value = 0 && a.time = now && a.others.isNone && a.sender < 2^160 && a.sender ≠ Sample.place.val)
        P.follow none (← c.upgraded j (Fin.ofNat _ a.sender)) now [] rest
      else do
        let (k,seen) ← a.again c.old j now
        P.follow C k a.time seen rest

/-- Computed: all of these calls succeed, one after another, and do what they say. `first` is the contract that the example of
the report creates. With `C` the second version has to be there at the end. -/
def Shown.holds (x : Shown) (P : Package) (init : Bytes) (need : Nat) (first : Option Stop) (C : Option Succession)
    (behind : State → State := id) : Bool :=
  let start := match x.creation with
    | none => first
    | some c => if C.isNone && c.founds P init need && c.sender < 2^160 && c.time < 2^64 && c.value ≤ ether then c.origin P init need false behind else none
  (do
    let s ← start
    let (j,now,seen) ← P.follow C s.state s.time [] x.before
    if x.inside then
      let c := x.call
      guard (c.sane P now && c.time = now && c.others.isNone)
      let data := calldata (P.spec.methods.find? (·.canonical == c.method)) c.args
      guard <| seen.any fun o => o.frame.owner = Sample.place && o.exit.success && o.frame.data == data &&
        o.frame.sender.val = c.sender && o.frame.value = c.value
    else discard <| x.call.again P j now
    return ()).isSome

/-- Some call of this method succeeds with the gas of one block, after a creation and the calls that `x` names. The machine of
the certificate has run them with the real Keccak function. A method in `Package.unbounded` needs such a call, because its bound can
be more gas than anybody has. Then `Package.Acts` allows every call to run out of gas, and code that never ends would meet it. -/
structure Package.Usable (P : Package) (init : Bytes) (need : Nat) (name : String) (x : Shown) : Prop where
  method : x.call.method = name
  succeeds : x.holds P init need none none = true

theorem Package.Usable.of_check {P : Package} {init : Bytes} {need : Nat} {name : String} {x : Shown}
    (ok : (x.call.method == name && x.holds P init need none none) = true) : P.Usable init need name x := by
  rw [Bool.and_eq_true,beq_iff_eq] at ok; exact ⟨ok.1,ok.2⟩

/-! ### The form in a report and in hints.json -/

def Sample.json (x : Sample) : Json :=
  .mkObj [("arguments",.arr (x.args.map Lean.toJson).toArray),("value",x.value),("time",x.time),("sender",x.sender)]

private def optional {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some x => f x

private def Partner.json (o : Partner) : Json :=
  .mkObj [("answer",o.word),("width",o.width),("replies",.arr (o.replies.map fun (m,w) => .mkObj [("method",.str m),("answer",w)]).toArray),
    ("later",optional (fun (first,m,w) => .mkObj [("after",.str first),("method",.str m),("answer",w)]) o.later),
    ("at",.arr (o.places.map Lean.toJson).toArray),
    ("callsBack",optional (fun (m,args,pays) => .mkObj [("method",.str m),("arguments",.arr (args.map Lean.toJson).toArray),("pays",optional Lean.toJson pays)]) o.back)]

private def Attempt.fields (a : Attempt) : List (String × Json) :=
  [("arguments",.arr (a.args.map Lean.toJson).toArray),("value",a.value),("time",a.time),("sender",a.sender),("others",optional Partner.json a.others)]

/-- The name of the method is left out, since the call stands with its method. -/
def Shown.json (x : Shown) : Json :=
  .mkObj (x.call.fields ++ [("creation",optional Sample.json x.creation),("inside",.bool x.inside),
    ("after",.arr (x.before.map fun a => .mkObj (("method",.str a.method) :: a.fields)).toArray)])

private def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do return ← (← j.getArr?).toList.mapM f

private def option {α : Type} (f : Json → Except String α) : Json → Except String (Option α)
  | .null => return none
  | j => some <$> f j

private def Sample.read (j : Json) : Except String Sample := do
  return {args := ← list Json.getNat? (← j.getObjVal? "arguments"), value := ← (← j.getObjVal? "value").getNat?,
          time := ← (← j.getObjVal? "time").getNat?, sender := ← (← j.getObjVal? "sender").getNat?}

private def Partner.read (j : Json) : Except String Partner := do
  return {
    word := ← (← j.getObjVal? "answer").getNat?
    width := ← match j.getObjVal? "width" with | .ok n => n.getNat? | .error _ => pure 4
    replies := ← list (fun r => do return (← (← r.getObjVal? "method").getStr?,← (← r.getObjVal? "answer").getNat?)) (← j.getObjVal? "replies")
    later := ← option (fun r => do
      return (← (← r.getObjVal? "after").getStr?,← (← r.getObjVal? "method").getStr?,← (← r.getObjVal? "answer").getNat?)) (← j.getObjVal? "later")
    places := ← list Json.getNat? (← j.getObjVal? "at")
    back := ← option (fun b => do
      return (← (← b.getObjVal? "method").getStr?,← list Json.getNat? (← b.getObjVal? "arguments"),← option Json.getNat? (← b.getObjVal? "pays"))) (← j.getObjVal? "callsBack")}

private def Attempt.read (method : String) (j : Json) : Except String Attempt := do
  let x ← Sample.read j
  return {method, args := x.args, value := x.value, time := x.time, sender := x.sender, others := ← option Partner.read (← j.getObjVal? "others")}

/-- The call of `method` that `Shown.json` writes. -/
def Shown.read (method : String) (j : Json) : Except String Shown := do
  return {
    creation := ← option Sample.read (← j.getObjVal? "creation")
    call := ← Attempt.read method j
    before := ← list (fun a => do Attempt.read (← (← a.getObjVal? "method").getStr?) a) (← j.getObjVal? "after")
    inside := ← (← j.getObjVal? "inside").getBool?}

/-- For each method, and at last for plain ether, the call that `text` names, if it has one and that holds. -/
def Package.recalled (P : Package) (text : String) (holds : Shown → Bool) : List (Option Shown) :=
  let calls := (Json.parse text).toOption.getD .null
  (P.spec.methods.map (·.canonical) ++ P.spec.receive.toList.map fun _ => "receive()").map fun name => do
    let x ← ((calls.getObjVal? name).bind (Shown.read name)).toOption
    _root_.guard (holds x)
    return x

end Hence.Core
