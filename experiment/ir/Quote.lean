import ir.PoolRows
import amm.Precision

namespace IR.Pool
open Curve3Pool Curve3Pool.Precision
set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

def hash1 : Nat := 0xb10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6

def bytes32 (v : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (v >>> (8*(31-i)))

def getDy (i j amount : Nat) : Dispatch.Input :=
  Dispatch.calldata ([0x5e,0x0d,0x44,0x3f] ++ bytes32 i ++ bytes32 j ++ bytes32 amount) 0

def world : View.World :=
  ⟨getDy 1 0 (9190*10^6), 1000,
    fun slot =>
      if slot = hash1 then 10^24 else
      if slot = hash1+1 ∨ slot = hash1+2 then 10^12 else
      if slot = 2 then 4000000 else
      if slot = 6 ∨ slot = 7 then 2000 else 0,
    fun n => if n = 1 then some hash1 else none⟩

def quote := View.invoke rows world [6562,7694] 6000
theorem fromPC0 : quote = .ok 9186281806570118582901
    [990810042210314007019906,3000000000000000000000000] := by decide +kernel
end IR.Pool
