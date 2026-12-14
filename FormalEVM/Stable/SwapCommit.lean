import FormalEVM.Stable.ScratchStore
import FormalEVM.Proof.Meter
import FormalEVM.V1.CommitWorld

namespace FormalEVM.Stable
open EVM World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def swapTopic := keccak "Exchange(address,address,address,uint256,uint256,uint256)".toUTF8.toList

def swapLog (self caller input output dx paid charge : Nat) : Storage.Log :=
  ⟨self,[swapTopic,caller,input,output],write 32 dx ++ write 32 paid ++ write 32 charge⟩

namespace SwapCommit

def firstWord (px u : Nat) := u ||| (((px >>> 128) <<< 128) % modulus)

def secondWord (py unitOut paid charge : Nat) :=
  (((charge <<< 128) % modulus + py) % modulus + modulus -
    (unitOut * ((charge + paid) % modulus)) % modulus) % modulus

structure Bounds (input output px py unitOut paid u charge : Nat) : Prop where
  src : input < modulus
  dst : output < modulus
  oldX : px < modulus
  oldY : py < modulus
  unit : unitOut < modulus
  payout : paid < modulus
  newX : u < modulus
  fee : charge < modulus

def start (sender dx paid charge input output px py unitOut u : Nat) (tail : List Nat) : Frame :=
  ⟨1202,[],scratch ([1,sender,paid,dx,input,output,px,py,unitOut,paid,u,charge] ++ tail)⟩

def post (e : Storage.Env) (s : Storage.State) (input output first second dx paid charge : Nat) :=
  let st := (s.store e input first).store e output second
  {st with logs := st.logs ++ [swapLog e.self e.caller input output dx paid charge]}

open Storage (Meter)

def meter (e : Storage.Env) (s : Storage.State) (input output first second : Nat) :=
  let a := s.store e input first
  ((((Meter.fixed 34).seq (.put s e input first)).seq (.fixed 56)).seq
    (.put a e output second)).seq (.fixed (36 + 11 + 2643 + 4))

def receipt (p : Process) (input output first second dx paid charge : Nat)
    (entry : State) :=
  let e := context p.journal p.env
  let s := project p.journal p.env.owner
  let fee := meter e s input output first second
  V1.Commit.receipt p (fee.seq (.fixed 106)) (post e s input output first second dx paid charge)
    (write 32 paid) entry

variable {r f u paid charge unitOut : Nat}

theorem firstWord_eq (hr : r < 2^128) (hf : f < 2^128) (hu : u < 2^128) :
    firstWord (V1.packedReserves r f) u = V1.packedReserves u f := by
  rw [firstWord,V1.unpackHigh f hr,Nat.or_comm]
  exact V1.Commit.combine hu hf

theorem secondWord_eq (hr : r < 2^128) (hf : f+charge < 2^128)
    (hp : paid < 2^128) (covered : (paid+charge)*unitOut ≤ r) :
    secondWord (V1.packedReserves r f) unitOut paid charge =
      V1.packedReserves (r-(paid+charge)*unitOut) (f+charge) := by
  have M : modulus = 2^256 := rfl
  have shift : charge * 2^128 < modulus := by omega
  have upper : (f+charge+1) * 2^128 ≤ modulus := Nat.mul_le_mul_right _ hf
  rw [Nat.succ_mul,Nat.add_mul] at upper
  have full : charge * 2^128 + (r + f * 2^128) < modulus := by
    rw [Nat.add_comm (charge * _),Nat.add_assoc,Nat.add_comm r]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) upper
  have paidSum : charge + paid < modulus := by omega
  have fits : (paid+charge)*unitOut < modulus := by omega
  rw [secondWord,V1.packedReserves,V1.packedReserves,Nat.shiftLeft_eq,Nat.mod_eq_of_lt shift,
    Nat.mod_eq_of_lt full,Nat.mod_eq_of_lt paidSum,Nat.add_comm charge paid,Nat.mul_comm unitOut,
    Nat.mod_eq_of_lt fits,Nat.add_mul f charge]
  have sub : charge * 2^128 + (r+f*2^128) + modulus - (paid+charge)*unitOut =
      r - (paid+charge)*unitOut + (f*2^128 + charge*2^128) + modulus := by omega
  rw [sub,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

end SwapCommit
end FormalEVM.Stable
