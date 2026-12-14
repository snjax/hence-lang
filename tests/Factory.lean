import FormalEVM.World.CallLink
import FormalEVM.Exchange.Factory

open FormalEVM FormalEVM.World FormalEVM.World.Calls FormalEVM.World.Execution
#print axioms StaticRead.Site.execute
#print axioms StaticRead.Site.checked
#print axioms StaticRead.clean
#print axioms Exchange.Factory.selector
#print axioms Exchange.Factory.message
#print axioms Exchange.Factory.replay
#print axioms Exchange.Factory.checked

namespace FactoryTest
private def pool : Address := 100
private def target : Address := 200
private def asset : Address := 300
private def parent : Bytes := [
  0x5a,0xfa,0x15,0x60,32,0x3d,0x10,0x17,0x60,26,0x57,
  0x5f,0x51,0x80,0x60,160,0x1c,0x60,26,0x57,
  0x5f,0x52,0x60,32,0x5f,0xf3,0x5b,0x5f,0x5f,0xfd]

private def journal (code : Bytes) (depth : Nat) (warm : Bool) : State :=
  {ledger := {state := {},balance := fun _ => 0,
              code := fun who => if who = pool then parent else if who = target then code else []}
   depth,warm := fun _ => warm}
private def call (code : Bytes) (gas depth : Nat) (warm : Bool) : Process :=
  {env := ⟨pool,pool,400,0,[],gas,false⟩
   cpu := ⟨0,[target.val,0,36,0,32,999],Exchange.Factory.query asset⟩
   journal := journal code depth warm}

example (code : Bytes) (gas depth : Nat) (warm : Bool) :
    Exchange.Factory.Site (call code gas depth warm) target asset [999] ∧
    StaticRead.Guard (image (call code gas depth warm)) 2 26 :=
  StaticRead.site (p := call code gas depth warm) (c := parent) (pc := 0) (dst := 26)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl
    (by change 32 ≤ 36; decide) (by decide)

example : StaticRead.scanSite (parent.set 15 161) 0 26 = false := by decide +kernel

private def check (code : Bytes) (gas := 42000) (depth := 0) (warm := false) :=
  (eval (journal code depth warm) (call code gas depth warm)).map fun a =>
    (a.exit,gas-a.gasLeft,a.observed.length)
private def echo : Bytes := [0x60,4,0x35,0x5f,0x52,0x60,32,0x5f,0xf3]
private def answer (x len : UInt8) : Bytes := [0x60,x,0x5f,0x52,0x60,len,0x5f,0xf3]
private def dirty : Bytes := [0x74,1] ++ List.replicate 20 0 ++ [0x5f,0x52,0x60,32,0x5f,0xf3]
-- Read arguments, trailing bytes, largest clean address, first dirty one.
#guard check echo == some (.returned (EVM.write 32 asset.val),2685,1)
#guard check echo 185 0 true == some (.returned (EVM.write 32 asset.val),185,1)
#guard check (answer 0 32) == some (.returned (EVM.write 32 0),2682,1)
#guard check (answer 123 33) == some (.returned (EVM.write 32 123),2685,1)
#guard check (answer 123 31) == some (.reverted [],2650,1)
#guard check ([0x73] ++ List.replicate 20 255 ++ [0x5f,0x52,0x60,32,0x5f,0xf3]) ==
  some (.returned (EVM.write 32 (2^160-1)),2682,1)
#guard check dirty == some (.reverted [],2677,1)
-- Empty, REVERT with clean payload, refusal, violation of STATICCALL.
#guard check [] == some (.reverted [],2634,1)
#guard check [0x60,1,0x5f,0x52,0x60,32,0x5f,0xfd] == some (.reverted [],2650,1)
#guard check echo 42000 1024 == some (.reverted [],2634,0)
#guard check [0x5f,0x5f,0x55] == some (.reverted [],41417,1)
-- OOG before GAS, before entry, after the call, before return. Unsupported child.
#guard check [] 1 == some (.exception,1,0)
#guard check echo 2601 == some (.exception,2601,0)
#guard check dirty 2676 == some (.exception,2676,1)
#guard check echo 2684 == some (.exception,2684,1)
#guard check [0xff] == none
end FactoryTest
