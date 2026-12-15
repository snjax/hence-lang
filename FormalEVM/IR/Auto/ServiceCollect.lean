import FormalEVM.Market.Token.Memory
import FormalEVM.World.ReadPath.Ops

/-! Check the common transferFrom window independently of the caller's
    continuation. The caller selects the amount and keeps an arbitrary tail.
    The two addresses come from CALLER and ADDRESS of the invoking frame. -/
namespace FormalEVM.IR.Auto.ServiceCollect
open EVM World.Execution Market.Token.Memory
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def check (code : Bytes) (pc perform : Nat) : Bool :=
  Region.sees code pc [
    .op 0x5b, .lit 4 collectId, .lit 1 224, .op 0x1b, .op 0x5f, .op 0x52,
    .lit 1 68, .op 0x52, .op 0x33, .lit 1 4, .op 0x52, .op 0x30, .lit 1 36, .op 0x52,
    .lit 1 32, .op 0x5f, .lit 1 100] && decide (perform = pc+27)

variable {code : Bytes} {pc perform : Nat} {m : Bytes} {xs : List Nat} {d : Snapshot}

private theorem store {off x g n : Nat} {buf : Bytes} (op : (code[pc]?.getD 0).toNat = 0x52)
    (len : m.length = n) (price : 3 + (memCost (off+32) - memCost n) = g)
    (data : put m off (write 32 x) = buf) (room : xs.length ≤ 1024) :
    ReadPath code d ⟨pc,off::x::xs,m⟩ g ⟨pc+1,xs,buf⟩ := by
  apply ReadPath.one
  · simp only [EVM.step,op]
    change EVM.Action.next (3 + (memCost (off+32) - memCost m.length)) _ = _
    rw [len,price,data]
  · rw [← price]; exact ⟨by omega,room⟩

private theorem shl (op : (code[pc]?.getD 0).toNat = 0x1b) (room : xs.length < 1024) :
    ReadPath code d ⟨pc,224::collectId::xs,m⟩ 3 ⟨pc+1,(collectId <<< 224)::xs,m⟩ :=
  ReadPath.one (by simp only [EVM.step,op]; rfl) ⟨by decide,room⟩

local macro "walk_collect " steps:term,+ : tactic =>
  `(tactic| ($[refine ReadPath.first $steps (by decide) ?_]*))

theorem prepared {p : Process} {n : Nat}
    (ok : check code pc perform = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,n::xs,m⟩)
    (mem : m.length = 64) (wide : xs.length ≤ 1017) :
    let r := Transfer.Request.transferFrom p.env.sender p.env.owner n
    Gate.Linear p 51 (next p 51 ⟨perform,100::0::32::xs,r.bytes⟩ p.journal) := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dest,⟨tagOp,tag⟩,⟨shiftOp,bits⟩,shift,z,h,⟨amtOp,amt⟩,a,caller,
    ⟨srcOp,src⟩,b,addr,⟨dstOp,dst⟩,c,⟨outOp,out⟩,zero,⟨sizeOp,size⟩,_⟩,rfl⟩ := ok
  intro r
  suffices path : ReadPath code (snapshot p) ⟨pc,n::xs,m⟩ 51
      ⟨pc+27,100::0::32::xs,r.bytes⟩ from path p img rfl cpu
  walk_collect ReadPath.dest dest (by simp; omega),
    ReadPath.one (Proof.Steps.push4 tagOp tag) (by simp; omega),
    ReadPath.push1 _ shiftOp bits (by simp; omega), shl shift (by simp; omega),
    ReadPath.zero z (by simp; omega), store (g:=3) h mem (by decide)
      (header_ok collectId (by rfl)) (by simp; omega),
    ReadPath.push1 _ amtOp amt (by simp; omega),
    store (g:=9) a (header_length _ mem) (by decide)
      (amount (n:=64) mem (by decide) collectId n) (by omega),
    ReadPath.caller caller (by omega), ReadPath.push1 _ srcOp src (by simp; omega),
    store (g:=3) b (staged_length ..) (by decide) (putSender ..) (by omega),
    ReadPath.address addr (by omega), ReadPath.push1 _ dstOp dst (by simp; omega),
    store (g:=3) c (middle_length ..) (by decide) (finishCollect ..) (by omega),
    ReadPath.push1 _ outOp out (by omega), ReadPath.zero zero (by simp; omega),
    ReadPath.push1 _ sizeOp size (by simp; omega)
  exact ReadPath.refl _

end FormalEVM.IR.Auto.ServiceCollect
