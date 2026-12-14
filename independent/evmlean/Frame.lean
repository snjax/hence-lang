import Word
import Ethereum.Semantics

/-!
Compare a local step with the Cancun Xstep on the *same* instruction byte.
The reference state supplies the bounds on the local stack operands.
-/
namespace FormalEVM.Bridge
open Ethereum (State UInt256)
open FormalEVM.EVM

def image (s : State) := s.executionEnv.code.data.toList

def frame (s : State) : Frame :=
  ⟨s.machineState.pc.toNat, s.machineState.stack.map UInt256.toNat,
   s.machineState.memory.data.toList⟩

def gas (s : State) := s.machineState.gasAvailable.toNat

def refStep (s : State) := Ethereum.EVM.Xstep .cancun (Ethereum.EVM.D_J s.executionEnv.code 0) s

def advance (s : State) (cost : Nat) (st : List UInt256) : State :=
  {s with
    machineState.stack := st
    machineState.gasAvailable := s.machineState.gasAvailable.subNat cost
    machineState.pc := s.machineState.pc + ⟨1⟩
    machineState.execLength := s.machineState.execLength + 1}

def Agree (s : State) (i : Input) (cost : Nat) (st : List UInt256) : Prop :=
  step (image s) i (frame s) =
    .next cost ⟨s.machineState.pc.toNat + 1, st.map UInt256.toNat, s.machineState.memory.data.toList⟩ ∧
  refStep s =
    if gas s < cost then .error .OutOfGass
    else if st.length > 1024 then .error .StackOverflow
    else .ok (advance s cost st, .none)

theorem lookup {s : State} {op : UInt8}
    (h : (image s)[(frame s).pc]? = some op) :
    s.executionEnv.code.get? s.machineState.pc.toNat = some op := by
  rw [← h]
  unfold ByteArray.get? image frame
  simp only [Array.getElem?_toList]
  split
  next yes =>
    rw [getElem?_pos s.executionEnv.code.data s.machineState.pc.toNat (show s.machineState.pc.toNat < s.executionEnv.code.data.size from yes)]
    rfl
  next no =>
    rw [getElem?_neg s.executionEnv.code.data s.machineState.pc.toNat (show ¬ s.machineState.pc.toNat < s.executionEnv.code.data.size from no)]

theorem advanced {s : State} {cost : Nat} {st : List UInt256}
    (small : s.machineState.pc.toNat + 1 < modulus) :
    frame (advance s cost st) =
      ⟨s.machineState.pc.toNat + 1, st.map UInt256.toNat, s.machineState.memory.data.toList⟩ ∧
    gas (advance s cost st) = gas s - cost := by
  constructor
  · simp only [frame,advance,Word.add,show (⟨1⟩ : UInt256).toNat = 1 from rfl,Nat.mod_eq_of_lt small]
  · exact Ethereum.Sat256.subNat_toNat _ _

end FormalEVM.Bridge
