import FormalEVM.Market.Peer
import FormalEVM.Proof.MemOps

/-! Shared ABI construction proofs, independently of the prior memory size,
    including 4-byte overlap between the selector and the first argument. -/
namespace FormalEVM.Market.Peer
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

def header (id : Nat) (m : Bytes) := write 32 (id <<< 224) ++ m.drop 32

def storeFee (m : Bytes) (off : Nat) := 3 + expand m off 32

variable {c m buf : Bytes} {pc id off x dest : Nat} {s : List Nat} {i : Input}

theorem store (op : (c[pc]?.getD 0).toNat = 0x52)
    (put : EVM.put m dest (write 32 x) = buf) (room : s.length ≤ 1024) :
    Path c i ⟨pc,dest::x::s,m⟩ (storeFee m dest) ⟨pc+1,s,buf⟩ := by
  refine Path.cons (g:=storeFee m dest) (b:=⟨pc+1,s,buf⟩) ?_
    ⟨by unfold storeFee;omega,room⟩ (.refl _)
  simp only [step,op,put]; rfl

theorem appendWord {front : Bytes} (len : front.length = dest) :
    EVM.put (front ++ m.drop dest) dest (write 32 x) =
      front ++ write 32 x ++ m.drop (dest+32) := by
  have inRange : 0 + dest ≤ (front ++ m.drop dest).length := by simp [len]
  rw [EVM.put,show (write 32 x).isEmpty = false from rfl,ite_eq_right (by decide),
    write_length,sliceTaken inRange,List.drop_zero,List.take_left' len,←List.drop_drop,
    List.drop_left' len,List.drop_drop]

structure Argument (c : Bytes) (pc off dest : Nat) : Prop where
  push : (c[pc]?.getD 0).toNat = 0x60
  offset : read 1 (c.drop (pc+1)) = off
  load : (c[pc+2]?.getD 0).toNat = 0x35
  pushDest : (c[pc+3]?.getD 0).toNat = 0x60
  target : read 1 (c.drop (pc+4)) = dest
  save : (c[pc+5]?.getD 0).toNat = 0x52

theorem Argument.run (h : Argument c pc off dest)
    (effect : EVM.put m dest (write 32 (word i off)) = buf) (room : s.length ≤ 1022) :
    Path c i ⟨pc,s,m⟩ (9+storeFee m dest) ⟨pc+6,s,buf⟩ := by
  have pre : Path c i ⟨pc,s,m⟩ 9 ⟨pc+5,dest::word i off::s,m⟩ := by
    refine Path.first (Proof.Steps.push1 h.push h.offset) (by simp;omega) ?_
    refine Path.first (g:=3) (b:=⟨pc+3,word i off::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [step,h.load];rfl
    exact Path.first (Proof.Steps.push1 h.pushDest h.target) (by simp;omega) (.refl _)
  exact pre.trans (store h.save effect (by omega))

structure Head (c : Bytes) (pc id off : Nat) : Prop where
  push : (c[pc]?.getD 0).toNat = 0x63
  selector : read 4 (c.drop (pc+1)) = id
  shift : (c[pc+5]?.getD 0).toNat = 0x60
  amount : read 1 (c.drop (pc+6)) = 224
  left : (c[pc+7]?.getD 0).toNat = 0x1b
  zero : (c[pc+8]?.getD 0).toNat = 0x5f
  save : (c[pc+9]?.getD 0).toNat = 0x52
  arg : Argument c (pc+10) off 4
  exactWord : ((id <<< 224) % modulus) = (id <<< 224)
  leading : (write 32 (id <<< 224)).take 4 = write 4 id

def headFee (id : Nat) (m : Bytes) :=
  11 + storeFee m 0 + (9 + storeFee (header id m) 4)

theorem Head.run (h : Head c pc id off) (i : Input) (m : Bytes)
    (room : s.length ≤ 1022) :
    Path c i ⟨pc,s,m⟩ (headFee id m) ⟨pc+16,s,first id (word i off) ++ m.drop 36⟩ := by
  have pre : Path c i ⟨pc,s,m⟩ 11 ⟨pc+9,0::(id <<< 224)::s,m⟩ := by
    refine Path.first (Proof.Steps.push4 h.push h.selector) (by simp;omega) ?_
    refine Path.first (Proof.Steps.push1 h.shift h.amount) (by simp;omega) ?_
    refine Path.first (g:=3) (b:=⟨pc+8,(id <<< 224)::s,m⟩) ?_ (by simp;omega) ?_
    · simp only [step,h.left,h.exactWord]; rfl
    exact Path.first (World.Execution.Gate.pushZero h.zero) (by simp;omega) (.refl _)
  have a := pre.trans (store (buf:=header id m) h.save rfl (by omega))
  refine a.trans (h.arg.run ?_ room)
  have head : EVM.slice (header id m) 0 4 = write 4 id := by
    rw [sliceTaken (by simp [header];omega),List.drop_zero,header,
        List.take_append_of_le_length (by simp),h.leading]
  rw [EVM.put,show (write 32 (word i off)).isEmpty = false from rfl,
    ite_eq_right (by decide),write_length,head]
  unfold header first
  rw [List.drop_append,EVM.write_length,List.drop_drop]
  rfl

end FormalEVM.Market.Peer
