import FormalEVM.V1.Packet

namespace FormalEVM.Liquidity
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 780000

/-- An incoming call has four words. An outgoing call needs three, but
    the fourth word remains in memory after the first leg of a trade. -/
structure Packet extends V1.Packet where
  compact : Bool

namespace Packet

def short (a : Packet) := !a.collect && a.compact
def width (a : Packet) := if a.short then 96 else 128
def tail (a : Packet) :=
  write 32 a.sender.val ++ write 32 a.w2 ++ (if a.short then [] else write 32 a.w3)
def memory (a : Packet) := write 32 (Token.header a.method).selector ++ a.tail
def input (a : Packet) : Input := ⟨slice a.memory 28 a.size, 0⟩

@[simp] theorem memory_length (a : Packet) : a.memory.length = a.width := by
  unfold width memory tail
  split <;> simp_all

theorem room (a : Packet) : 32 ≤ a.memory.length := by
  rw [memory_length,width]
  split <;> decide

theorem same (a : Packet) : a.input = a.toPacket.input := by
  rcases a with ⟨⟨b,_,_,_,_⟩,c⟩
  cases b <;> cases c <;> rfl

theorem decodes (a : Packet) (ok : a.amount < modulus) : Token.Decodes a.method a.input := by
  rw [same]
  exact a.toPacket.decodes ok

theorem amount_args (a : Packet) (ok : a.amount < modulus) :
    Token.arguments a.method a.input = a.args := by
  rw [same]
  exact a.toPacket.amount_args ok

end Packet
end FormalEVM.Liquidity
