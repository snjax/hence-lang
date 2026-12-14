import FormalEVM.Proof.Cell.Code
import FormalEVM.Proof.Cell.Tight.Code

namespace FormalEVM.Proof.Cell.Deferred
open EVM

def gate (dest : UInt8) : Bytes := [0x60,dest,0x57]
def store : Bytes := [0x81,0x5f,0x55]
def send : Bytes := [0x5f,0x52,0x60,32,0x5f,0xf3]
def save (dest : UInt8) := store ++ (gate dest ++ send)
def suffix (mixed : Bool) (dest : UInt8) :=
  if mixed then gate dest ++ save dest else save dest

def runtime (compact mixed : Bool) (r w : Nat) (fragment : Bytes) : Bytes :=
  if compact then Tight.image r w (fragment ++ suffix mixed 26)
  else Cell.image r w (fragment ++ suffix mixed 39)

end FormalEVM.Proof.Cell.Deferred
