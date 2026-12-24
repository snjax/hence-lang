import Hence.Core.Sound.Renewed
import Hence.Core.Sound.Asked

/-! The search for a creation that succeeds. It runs the initcode on arguments that look useful.
Nothing here is trusted: `Package.Founded.of_check`, `Package.Asked.of_check` and `Succession.Renewed.of_check` run the
example once more. -/
namespace Hence.Core
open EVM (Bytes)

/-- The constants of the code. A condition of the constructor compares with one of them. -/
private partial def pushed (code : ByteArray) (pc : Nat := 0) (found : List Nat := []) : List Nat :=
  if h : pc < code.size then
    let n := EVM.width code[pc].toNat
    let v := (code.extract (pc+1) (pc+1+n)).foldl (fun v b => v * 256 + b.toNat) 0
    pushed code (pc+1+n) (if n = 0 ∨ found.contains v then found else v :: found)
  else found

/-- The `k`-th guess. The first ones are simple, so that an example is easy to read. -/
private def Sample.guess (slots : List Spec.Slot) (paid : Bool) (time : Nat) (numbers : Array Nat) (k : Nat) : Sample :=
  let mix (i : Nat) := (k * 2654435761 + i * 40503 + k * k * 97 + 12345) % 4294967291
  let simple := [1,0,2,100,10^18][k]?
  let pick (i : Nat) : Nat := simple.getD (numbers[mix i % numbers.size]?.getD 1)
  let args := slots.mapIdx fun i s =>
    let n := if s.wire == .address then (if k % 7 = 6 then 0 else 0xa11ce000 + (if k % 7 = 5 then 0 else i)) else pick i
    if s.accepts n then n else if s.accepts (n % 2) then n % 2 else 0
  {args, time, value := if paid ∧ k % 2 = 1 then pick slots.length else 0}

/-- Numbers that such a code may compare with. -/
private def Package.numbers (code : Bytes) (time : Nat) : Array Nat :=
  let near := (pushed ⟨code.toArray⟩).flatMap fun n => [n,n+1,n-1]
  ([1,2,3,10,1000,10^6,10^12,10^18,10^24,time,time+1,time+86400,time+10^8,time-1] ++ near).eraseDups.toArray

/-- A creation that succeeds, unless none of `tries` guesses does or `seconds` have passed. -/
def Package.sample (P : Package) (init : Bytes) (need : Nat) (tries : Nat := 2000) (seconds : Nat := 20) : IO (Option Sample) := do
  -- a day that every declared clock can show
  let time := match P.clock with | none => 1800000000 | some n => 1800000000 % 2^n
  let numbers := Package.numbers init time
  let slots := Spec.flat P.spec.creation.inputs
  let stop := (← IO.monoMsNow) + 1000 * seconds
  for k in [0:tries] do
    if (← IO.monoMsNow) > stop then return none
    let x := Sample.guess slots P.spec.creation.payable time numbers k
    if x.founds P init need then return some x
  return none

/-- A call after the creation `x` that asks a library and succeeds. All methods get the first guess before one of them
gets the second. -/
def Package.sampleCall (P : Package) (init : Bytes) (need : Nat) (x : Sample) (tries : Nat := 300) (seconds : Nat := 20) :
    IO (Option Bytes) := do
  let numbers := Package.numbers P.runtime x.time
  let stop := (← IO.monoMsNow) + 1000 * seconds
  for k in [0:tries] do
    for m in P.spec.methods do
      if (← IO.monoMsNow) > stop then return none
      let args := (Sample.guess (Spec.flat m.inputs) false x.time numbers k).args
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
    let words := (List.range 32).map (j.ledger.state.current Sample.place)
    let stored := words.flatMap fun w => if w = 0 then [] else (List.range 13).map fun k => w >>> (8*k)
    let all := (Sample.deployer.val :: x.args ++ stored).map (· % 2^160) |>.filter (· ≠ 0) |>.eraseDups
    all.map (Fin.ofNat (2^160)) |>.find? fun who => C.renews init need x who
  | _ => none

end Hence.Core
