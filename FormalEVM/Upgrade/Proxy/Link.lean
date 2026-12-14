import FormalEVM.Upgrade.Proxy.Code
import FormalEVM.Upgrade.Second.Methods
import FormalEVM.World.StraightStorage
import FormalEVM.World.ExecutionStorage

namespace FormalEVM.Upgrade.Proxy
open World World.Calls World.Execution
set_option maxRecDepth 5000

structure Addresses where
  first : Address
  second : Address

namespace Addresses

variable (d : Addresses)

def delta := (d.second.val + 2^160 - d.first.val) % 2^160
def base := (d.first.val + 2^160 - d.delta) % 2^160

/-- The two deployment addresses are PUSH20 immediates, so the only mutable
    routing state is the version already covered by the DSL's invariant. -/
def runtime : Bytes :=
  [54,95,95,55,96,32,95,54,95,95,84,115] ++ EVM.write 20 d.delta ++
  [2,115] ++ EVM.write 20 d.base ++ [1,90,244,21,96,64,87,61,95,243,91,95,95,253]

def creation : Bytes :=
  [52,96,21,87,51,96,1,85,96,1,95,85,96,68,128,96,25,95,57,95,243,91,95,95,253] ++ d.runtime

theorem jumps : EVM.jumpdests d.runtime = [64] := by rfl

def word (v : Nat) := (d.base + d.delta * v % EVM.modulus) % EVM.modulus

theorem link (v : Nat) (hv : v = 1 ∨ v = 2) :
    Fin.ofNat (2^160) (d.word v) = if v = 1 then d.first else d.second := by
  apply Fin.ext
  have a := d.first.isLt
  have b := d.second.isLt
  rcases hv with rfl|rfl <;> simp [word,base,delta,EVM.modulus] <;> omega

theorem readDelta : EVM.read 20 (d.runtime.drop 12) = d.delta := by
  rw [show EVM.read 20 (d.runtime.drop 12) = EVM.read 20 (EVM.write 20 d.delta) by rfl,
      EVM.read_write,Nat.mod_eq_of_lt (show d.delta < 256^20 from Nat.mod_lt _ (by decide))]

theorem readBase : EVM.read 20 (d.runtime.drop 34) = d.base := by
  rw [show EVM.read 20 (d.runtime.drop 34) = EVM.read 20 (EVM.write 20 d.base) by rfl,
      EVM.read_write,Nat.mod_eq_of_lt (show d.base < 256^20 from Nat.mod_lt _ (by decide))]

end Addresses

def sample : Addresses := ⟨0x401,0x402⟩

theorem sampleRuntime : sample.runtime = code := by decide +kernel
theorem sampleCreation : sample.creation = init := by decide +kernel

structure Linked (d : Addresses) (j : State) (owner : Address)
    (image : Bytes := Second.code) : Prop where
  proxy : j.ledger.code owner = d.runtime
  first : j.ledger.code d.first = Upgrade.code
  second : j.ledger.code d.second = image
  native : precompile owner = false
  native1 : precompile d.first = false
  native2 : precompile d.second = false

end FormalEVM.Upgrade.Proxy
