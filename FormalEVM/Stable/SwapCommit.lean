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
  ⟨1206,[],scratch ([1,sender,paid,dx,input,output,px,py,unitOut,paid,u,charge] ++ tail)⟩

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

end SwapCommit
end FormalEVM.Stable
