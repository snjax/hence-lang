import FormalEVM.IR.Auto.GuardSlot
import FormalEVM.World.LocalCreateSegment
import FormalEVM.Proof.Arithmetic

/-! Exact no-output ABI check on a resumed CALL. The caller deliberately
    rejects even a successful child returning one zero byte. All rollback
    outcomes retain observations, including the child and its descendants. -/
namespace FormalEVM.IR.Auto.EmptyReply
open EVM World.Execution

def check (code : Bytes) (pc : Nat) : Bool :=
  Region.sees code pc [.op 0x15,.op 0x3d,.op 0x17] && GuardSlot.branch code (pc+3)

def after (code : Bytes) (pc : Nat) := GuardSlot.fallThrough code (pc+3)

variable {code mem : Bytes} {pc fuel status addr key : Nat} {p : Process} {entry : State}
    {xs : List Nat} {i : Input}

private theorem iszero (op : (code[pc]?.getD 0).toNat = 0x15) (width : xs.length ≤ 1022) :
    EVM.Path code i ⟨pc,status::xs,mem⟩ 3 ⟨pc+1,flag (status = 0)::xs,mem⟩ := by
  refine .first (g := 3) (b := ⟨pc+1,flag (status = 0)::xs,mem⟩)
    ?_ (by simp; omega) (.refl _)
  simp only [EVM.step,op]

private theorem test {n z : Nat} (op : (code[pc]?.getD 0).toNat = 0x17)
    (branch : GuardSlot.branch code (pc+1) = true) (width : xs.length ≤ 1022) :
    EVM.Path code i ⟨pc,n::z::xs,mem⟩ 16
      ⟨if n ||| z = 0 then GuardSlot.fallThrough code (pc+1)
        else GuardSlot.target code (pc+1),xs,mem⟩ := by
  refine .first (g := 3) (b := ⟨pc+1,(n ||| z)::xs,mem⟩)
    ?_ (by simp; omega) (GuardSlot.jump branch width)
  simp only [EVM.step,op]

theorem segment (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,status::xs,mem⟩) (width : xs.length ≤ 1022) :
    LocalCreate.Segment p 21
      ⟨if p.returnData = [] ∧ status ≠ 0 then after code pc else GuardSlot.target code (pc+3),
       xs,mem⟩ := by
  simp only [check,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨z,n,op,_⟩,branch⟩ := ok
  have pre := LocalCreate.Segment.pure (iszero z width) img cpu
  let q := next p 3 ⟨pc+1,flag (status = 0)::xs,mem⟩ p.journal
  have size : opcode q = 0x3d := by
    change ((image p)[pc+1]?.getD 0).toNat = _
    rw [img,n]
  have read := pre.trans (LocalCreate.Segment.single (by rw [size]; decide)
    (step_returndatasize size) (by decide) (by simp [next]; omega))
  let r := next p 5 ⟨pc+2,p.returnData.length::flag (status = 0)::xs,mem⟩ p.journal
  have last := LocalCreate.Segment.pure (p := r) (test (n := p.returnData.length)
    (z := flag (status = 0)) (mem := mem) op branch width) img rfl
  simp only [Nat.or_eq_zero_iff,List.length_eq_zero_iff,Proof.flag_zero] at last
  exact read.trans last

theorem reject (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[status,addr,key],mem⟩)
    (bad : status = 0 ∨ p.returnData ≠ []) (room : p.env.gas < fuel) :
    LocalCreate.drive entry fuel p = Gate.rejected entry p 26 := by
  have pre := segment ok img cpu (by simp)
  rw [ite_eq_right (by rintro ⟨blank,good⟩; exact bad.elim good (· blank))] at pre
  refine pre.revert ?_ (by simp) room
  rw [img]
  exact GuardSlot.denial (Bool.and_eq_true_iff.mp ok).2

theorem success (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[status,addr,key],mem⟩)
    (good : status ≠ 0) (blank : p.returnData = []) (room : p.env.gas < fuel)
    {result : Option Outcome}
    (tail : 21 ≤ p.env.gas → ∀ n, p.env.gas - 21 < n →
      LocalCreate.drive entry n (next p 21 ⟨after code pc,[addr,key],mem⟩ p.journal) = result) :
    LocalCreate.drive entry fuel p =
      if p.env.gas < 21 then some ⟨entry,.exception,0,p.observations⟩ else result := by
  have pre := segment ok img cpu (by simp)
  rw [ite_eq_left (And.intro blank good)] at pre
  exact pre room tail

end FormalEVM.IR.Auto.EmptyReply
