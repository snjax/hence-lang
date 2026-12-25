import Hence.Core.Sound.Renewed
import Hence.Core.Sound.Asked

/-! The search for a creation that succeeds. It runs the initcode on arguments that look useful.
Nothing here is trusted: `Package.Founded.of_check`, `Package.Asked.of_check` and `Succession.Renewed.of_check` run the
example once more. -/
namespace Hence.Core
open EVM (Bytes)

/-- The slots of the single fields. The compiler can put them behind a table with addresses as keys, so not even the
first one has to be small. -/
def Package.fields (P : Package) : List Nat :=
  P.layout.entries.flatMap fun | .scalar slots => slots | _ => []

/-- The constants of the code. A condition of the constructor compares with one of them. -/
partial def pushed (code : ByteArray) (pc : Nat := 0) (found : List Nat := []) : List Nat :=
  if h : pc < code.size then
    let n := EVM.width code[pc].toNat
    let v := (code.extract (pc+1) (pc+1+n)).foldl (fun v b => v * 256 + b.toNat) 0
    pushed code (pc+1+n) (if n = 0 ∨ found.contains v then found else v :: found)
  else found

/-- Those constants that look like addresses. Amounts are smaller, and a mask is next to a power of two. A source can let
only such an account do something, and nothing else says which one. -/
def accounts (constants : List Nat) : List Nat :=
  constants.filter fun n => 2^120 ≤ n && n < 2^160 && n &&& (n+1) ≠ 0 && n &&& (n-1) ≠ 0

/-- The `i`-th choice of a round, the same on every machine. Two choices of a round must not depend on each other. Else
a method that needs both the owner and a late time may never get them together. The steps are those of SplitMix64. -/
def mixed (round i : Nat) : Nat :=
  let x := (round * 1024 + i + 1) * 0x9e3779b97f4a7c15 % 2^64
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9 % 2^64
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb % 2^64
  x ^^^ (x >>> 31)

/-- The `k`-th guess. The first ones are simple, so that an example is easy to read. -/
private def Sample.guess (slots : List Spec.Slot) (paid : Bool) (time : Nat) (numbers times : Array Nat) (k : Nat) : Sample :=
  let mix := mixed k
  let simple := [1,0,2,100,10^18][k]?
  let pick (i : Nat) : Nat := simple.getD <|
    if times.size > 0 ∧ mix (i+50) % 4 = 0 then times[mix i % times.size]?.getD 1 else numbers[mix i % numbers.size]?.getD 1
  let fixed := (accounts numbers.toList).toArray
  -- numbers with the same bounds, such as two lengths of time, are seldom all right at once unless they are equal
  let same := mix 80 % 4 = 0
  let args := slots.mapIdx fun i s =>
    let n := if s.wire == .address then
        if fixed.size > 0 ∧ k % 3 = 1 then fixed[mix (i+90) % fixed.size]?.getD 1
        else if k % 7 = 6 then 0 else 0xa11ce000 + (if k % 7 = 5 then 0 else i)
      else pick (if same then 0 else i)
    if s.accepts n then n else if s.accepts (n % 2) then n % 2 else 0
  -- the owner can be a constant of the code
  let sender := if k % 3 = 2 then pick (slots.length + 1) % 2^160 else 0
  {args, time, value := if paid ∧ k % 2 = 1 then pick slots.length else 0, sender := if sender < 2^16 then 0xde9107e5 else sender}

/-- About as much wei as there is. A call that pays more would be an example that nobody can repeat. -/
def ether : Nat := 10^26

/-- Times that such a code may compare with. -/
private def Package.times (time : Nat) : List Nat := [time,time+1,time+86400,time+10^8,time-1]

/-- Numbers that such a code may compare with. -/
private def Package.numbers (code : Bytes) (time : Nat) : Array Nat :=
  let near := (pushed ⟨code.toArray⟩).flatMap fun n => [n,n+1,n-1]
  ([1,2,3,10,1000,10^6,10^12,10^18,10^24] ++ Package.times time ++ near).eraseDups.toArray

/-- A contract that reads the time may get one as an argument. -/
private def Package.clocks (P : Package) (time : Nat) : Array Nat :=
  if P.runtime.contains 0x42 then (Package.times time).toArray else #[]

/-- Up to `most` creations that succeed, among `tries` guesses. -/
def Package.samples (P : Package) (init : Bytes) (need most : Nat) (tries : Nat := 2000) : IO (List Sample) := do
  -- a day that every declared clock can show
  let time := match P.clock with | none => 1800000000 | some n => 1800000000 % 2^n
  let numbers := Package.numbers init time
  -- The runtime code is a part of `init`. In a long contract its constants outnumber those that the constructor compares
  -- its arguments with, and all of them are seldom right at once. So half of the rounds draw from the constructor's only.
  let before := init.take (init.length - P.runtime.length)
  let own := Package.numbers before time
  let clock := P.clocks time
  let ownClock := if before.contains 0x42 then clock else #[]
  let slots := Spec.flat P.spec.creation.inputs
  let mut found := []
  for k in [0:tries] do
    if found.length ≥ most then break
    let x := Sample.guess slots P.spec.creation.payable time (if mixed k 81 % 2 = 0 then own else numbers)
      (if mixed k 81 % 2 = 0 then ownClock else clock) k
    if !found.contains x && x.value ≤ ether && x.founds P init need then found := x :: found
  return found.reverse

/-- A creation that succeeds. -/
def Package.sample (P : Package) (init : Bytes) (need : Nat) : IO (Option Sample) :=
  return (← P.samples init need 1).head?

/-- A call after the creation `x` that asks a library and succeeds. All methods get the first guess before one of them
gets the second. -/
def Package.sampleCall (P : Package) (init : Bytes) (need : Nat) (x : Sample) (tries : Nat := 300) :
    IO (Option Bytes) := do
  let numbers := Package.numbers P.runtime x.time
  for k in [0:tries] do
    for m in P.spec.methods do
      let args := (Sample.guess (Spec.flat m.inputs) false x.time numbers (P.clocks x.time) k).args
      let data := EVM.write 4 (EVM.methodID m.canonical) ++ Abi.encode m.inputs args
      if P.asks init need x data then return some data
  return none

open World.Execution Storage Sound in
/-- Who can upgrade the contract that `x` creates. The authority is an argument, the deployer or an address that the
constructor has stored, perhaps next to other fields in the same word. -/
def Succession.sample (C : Succession) (init : Bytes) (need : Nat) (x : Sample) : Option World.Address :=
  let order := x.order C.base.whole init need
  match birth (H := EVM.Hash.keccak) order (C.base.whole.initcode init order) with
  | some (.created j) =>
    let words := C.base.whole.fields.map (j.ledger.state.current Sample.place)
    let stored := words.flatMap fun w => if w = 0 then [] else (List.range 13).map fun k => w >>> (8*k)
    let all := (x.deployer.val :: x.args ++ stored).map (· % 2^160) |>.filter (· ≠ 0) |>.eraseDups
    all.map (Fin.ofNat (2^160)) |>.find? fun who => C.renews init need x who
  | _ => none

end Hence.Core
