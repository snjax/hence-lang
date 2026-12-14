import FormalEVM.Proof.Inventory.Derived

/- Separate fixtures for a non-dense layout, the maximum total and one
   coordinate with no physical slot. No generator or compiler is invoked. -/
open FormalEVM FormalEVM.EVM FormalEVM.Proof.Inventory
open FormalEVM.DSL.Inventory (Scheme Entry)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def indices (x : String) := if x = "a" then 0 else if x = "b" then 255 else 7
private def cfg : Derived.Config := ⟨"z",indices⟩
private def omitted : Entry := ⟨"quantity",.read "z"⟩
private def direct : Entry := ⟨"level",.read "c"⟩
private def fromZ : Entry := ⟨"fromZ",.move "z" "b"⟩
private def intoZ : Entry := ⟨"intoZ",.move "b" "z"⟩
private def ordinary : Entry := ⟨"ordinary",.move "a" "b"⟩
private def four (n : Nat) : Scheme :=
  ⟨"Four",["a","z","b","c"],[("a",1),("z",n),("b",2),("c",0)],
    [omitted,direct,fromZ,intoZ,ordinary]⟩
private def high := four (2^256 - 4)

example : Derived.Valid high cfg := by decide +kernel
#guard high.Valid
#guard ¬ (four (2^256 - 3)).Valid
#guard ¬ Derived.Valid high ⟨"missing",indices⟩
#guard ¬ Derived.Valid high ⟨"z",fun _ => 0⟩
#guard ¬ Derived.Valid high ⟨"z",fun x => if x = "b" then 256 else indices x⟩

private def ret : Bytes := [0x5f,0x52,0x60,32,0x5f,0xf3]
private def check (n : Nat) (minus : Bytes) : Bool :=
  let accept := Derived.body (four n) cfg
  let a := [0x5f,0x54]
  let b := [0x60,255,0x54]
  let c := [0x60,7,0x54]
  let sum := a ++ b ++ [1] ++ c ++ [1]
  let start := [0x60,4,0x35] ++ b ++ [0x81,0x81]
  let guard := [0x10,0x60,37,0x57]
  let finish := [0x60,255,0x55,0]
  let take := start ++ guard ++ [3] ++ finish
  let give := start ++ a ++ [1] ++ c ++ [1] ++ minus ++ guard ++ [1] ++ finish
  let ab := [0x60,4,0x35] ++ a ++ [0x81,0x81] ++ guard ++ [0x81,0x90,3,0x5f,0x55] ++
    b ++ [1] ++ finish
  accept (sum ++ minus ++ ret) 0 37 omitted && accept (c ++ ret) 0 37 direct &&
    accept give 0 37 fromZ && accept take 0 37 intoZ && accept ab 0 37 ordinary &&
    !accept (sum ++ minus ++ ret) 0 37 direct &&
    !accept (sum ++ minus.set 1 0 ++ ret) 0 37 omitted &&
    !accept (a ++ b ++ [1] ++ minus ++ ret) 0 37 omitted &&
    !accept (give.set 4 7) 0 37 fromZ && !accept (give.set 10 3) 0 37 fromZ &&
    !accept (give.set (give.length-3) 7) 0 37 fromZ &&
    !accept give 0 38 fromZ && !accept take 0 37 fromZ &&
    !accept (take.set 12 1) 0 37 intoZ && !accept take 0 37 ordinary

example : check 3 [0x60,6,3] = true := by decide +kernel
example : check (2^256-4) ([0x7f] ++ List.replicate 32 255 ++ [3]) = true := by decide +kernel

private def boot : Bytes :=
  [0x34,0x15,0x60,8,0x57,0x5f,0x5f,0xfd,0x5b,
   0x60,1,0x5f,0x55,0x60,2,0x60,255,0x55,
   0x60,1,0x80,0x60,27,0x5f,0x39,0x5f,0xf3,0]

example : Boot.checked (Derived.physical high cfg) indices boot [0] = true := by decide +kernel
#guard !Boot.checked (Derived.physical high cfg) indices (boot.set 16 7) [0]
#guard !Boot.checked (Derived.physical high cfg) indices (boot.set 14 0) [0]
#guard !Boot.checked (Derived.physical high cfg) indices (boot.set 22 26) [0]

private def solo : Scheme := ⟨"Solo",["z"],[],[omitted]⟩
#guard Derived.Valid solo cfg
example : Derived.body solo cfg ([0x5f,0x5f,3] ++ ret) 0 37 omitted = true := by decide +kernel
