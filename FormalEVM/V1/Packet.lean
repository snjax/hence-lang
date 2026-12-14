import FormalEVM.Token.Address
import FormalEVM.World.Frame

namespace FormalEVM.V1
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 640000

/-- Shape of the four words in the pool's memory at a token CALL.
    The last word survives a transfer but is not part of its calldata. -/
structure Packet where
  collect : Bool
  sender : World.Address
  pool : World.Address
  amount : Nat
  spare : Nat := 0

namespace Packet

def method (a : Packet) : Token.Method := if a.collect then .transferFrom else .transfer
def size (a : Packet) := (Token.header a.method).size
def w2 (a : Packet) := if a.collect then a.pool.val else a.amount
def w3 (a : Packet) := if a.collect then a.amount else a.spare

def tail (a : Packet) := write 32 a.sender.val ++ write 32 a.w2 ++ write 32 a.w3
def memory (a : Packet) := write 32 (Token.header a.method).selector ++ a.tail
def input (a : Packet) : Input := ⟨slice a.memory 28 a.size, 0⟩
def args (a : Packet) :=
  if a.collect then [a.sender.val,a.pool.val,a.amount] else [a.sender.val,a.amount]

@[simp] theorem tail_length (a : Packet) : a.tail.length = 96 := by simp [tail]
@[simp] theorem memory_length (a : Packet) : a.memory.length = 128 := by simp [memory]

theorem wire (a : Packet) :
    a.input.data = write 4 (Token.header a.method).selector ++
      (write 32 a.sender.val ++ write 32 a.w2 ++ (if a.collect then write 32 a.amount else [])) := by
  cases a with
  | mk collect => cases collect <;> rfl

private theorem read_prefix (n x : Nat) (rest : Bytes) :
    read n (write n x ++ rest) = read n (write n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [write,List.cons_append,EVM.read,List.headD_cons,List.tail_cons,ih]

private theorem drop_word (k n x : Nat) (rest : Bytes) :
    (write n x ++ rest).drop (n+k) = rest.drop k := by
  rw [← List.drop_drop]
  have h : (write n x ++ rest).drop n = rest := by
    simpa only [write_length] using List.drop_left (l₁ := write n x) (l₂ := rest)
  rw [h]

theorem amount_args (a : Packet) (ok : a.amount < modulus) :
    Token.arguments a.method a.input = a.args := by
  have sender : a.sender.val < 256^32 := Nat.lt_of_lt_of_le a.sender.isLt (by decide)
  have pool : a.pool.val < 256^32 := Nat.lt_of_lt_of_le a.pool.isLt (by decide)
  have n : a.amount < 256^32 := ok
  have u : Token.arg a.input 4 = a.sender.val := by
    rw [Token.arg,wire,List.append_assoc,drop_word 0,List.drop_zero,read_prefix,read_write,
      Nat.mod_eq_of_lt sender]
  have v : Token.arg a.input 36 = a.w2 := by
    rw [Token.arg,wire,List.append_assoc,drop_word 32,drop_word 0,List.drop_zero,read_prefix,
      read_write,Nat.mod_eq_of_lt]
    unfold w2; split <;> assumption
  cases c : a.collect
  · simp only [method,c,Bool.false_eq_true,↓reduceIte,args,Token.arguments,u,v,w2]
  · have w : Token.arg a.input 68 = a.amount := by
      rw [Token.arg,wire,List.append_assoc,drop_word 64,drop_word 32,drop_word 0,List.drop_zero,
        ite_eq_left c,read_write,Nat.mod_eq_of_lt n]
    simp only [method,c,↓reduceIte,args,Token.arguments,u,v,w2,w]

theorem decodes (a : Packet) (ok : a.amount < modulus) : Token.Decodes a.method a.input := by
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  · rw [← (Token.binding _).2.1,wire]
    cases a with
    | mk c => cases c <;> exact Nat.le_refl _
  · rw [← (Token.binding _).1,Token.sig,wire]
    rw [read_prefix]
    rw [read_write,Nat.mod_eq_of_lt]
    cases a with
    | mk c => cases c <;> simp [method,Token.header]
  · rw [amount_args _ ok]
    unfold DSL.Signature.accepts
    rw [Token.typed]
    cases a with
    | mk c sender pool n spare =>
      change n < 2^256 at ok
      cases c <;> simp [args,method,Token.inputTypes,DSL.Ty.fits,sender.isLt,pool.isLt,ok]

end Packet
end FormalEVM.V1
