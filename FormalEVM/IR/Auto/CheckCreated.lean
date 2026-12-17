import FormalEVM.IR.Auto.GuardSlot
import FormalEVM.World.LocalCreateSegment

/-! Check the result address and its code before any call. EXTCODESIZE reads
    an account's image without entering it. No claim about a subsequent CALL
    (including calls to precompiles) follows from passing these tests. -/
namespace FormalEVM.IR.Auto.CheckCreated
open EVM World.Execution

def second (code : Bytes) (pc : Nat) := GuardSlot.fallThrough code (pc+2)
def after (code : Bytes) (pc : Nat) := GuardSlot.fallThrough code (second code pc+3)

def check (code : Bytes) (pc : Nat) : Bool :=
  Region.sees code pc [.op 0x80,.op 0x15] &&
  GuardSlot.branch code (pc+2) &&
  Region.sees code (second code pc) [.op 0x80,.op 0x3b,.op 0x15] &&
  GuardSlot.branch code (second code pc+3)

variable {code mem : Bytes} {pc key a b fuel : Nat} {p : Process} {entry : State}
    {addr : World.Address} {i : Input}

private theorem dup (h : (code[pc]?.getD 0).toNat = 0x80) :
    EVM.Path code i ⟨pc,[a,key],mem⟩ 3 ⟨pc+1,[a,a,key],mem⟩ := by
  refine .first (g := 3) (b := ⟨pc+1,[a,a,key],mem⟩) ?_ (by simp) (.refl _)
  simp only [EVM.step,h]
  rfl

private theorem test (h : (code[pc]?.getD 0).toNat = 0x15)
    (ok : GuardSlot.branch code (pc+1) = true) :
    EVM.Path code i ⟨pc,[a,b,key],mem⟩ 16
      ⟨if a = 0 then GuardSlot.target code (pc+1) else GuardSlot.fallThrough code (pc+1),
       [b,key],mem⟩ := by
  refine .first (g := 3) (b := ⟨pc+1,[flag (a = 0),b,key],mem⟩) ?_ (by simp) ?_
  · simp only [EVM.step,h]
  have q := GuardSlot.jump (i := i) (value := flag (a = 0)) (mem := mem) (xs := [b,key]) ok (by simp)
  by_cases z : a = 0 <;> simpa only [flag,z,↓reduceIte,Nat.one_ne_zero] using q

private theorem touch (warm : p.journal.warm addr = true) : p.journal.touch addr = p.journal := by
  have h : (fun x => x == addr || p.journal.warm x) = p.journal.warm := by
    funext x
    by_cases eq : x = addr <;> simp [eq,warm]
  rw [World.Calls.Journal.touch, h]

private theorem ext (op : opcode p = 0x3b) (stack : p.cpu.stack = [addr.val,addr.val,key])
    (warm : p.journal.warm addr = true) :
    LocalCreate.Segment p 100 ⟨p.cpu.pc+1,[(p.journal.ledger.code addr).length,addr.val,key],p.cpu.memory⟩ := by
  refine LocalCreate.Segment.single (by rw [op]; decide) ?_ (by decide) (by simp)
  unfold opcode at op
  rw [World.Execution.step, Storage.step, EVM.step]
  dsimp only
  rw [op]
  change extra p = _
  rw [extra]
  dsimp only
  have narrow : Fin.ofNat (2^160) addr.val = addr := Fin.ext (Nat.mod_eq_of_lt addr.isLt)
  rw [op,stack]
  simp only [narrow,warm,↓reduceIte,touch warm]

private theorem first (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[a,key],mem⟩) :
    LocalCreate.Segment p 19 ⟨if a = 0 then GuardSlot.target code (pc+2) else second code pc,
      [a,key],mem⟩ := by
  simp only [check, Region.sees, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨d,z,_⟩,branch⟩,_⟩,_⟩ := ok
  exact LocalCreate.Segment.pure ((dup d).trans (test z branch)) img cpu

/-- A failed CREATE pushes zero, so EXTCODESIZE is never reached. -/
theorem zero (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[0,key],mem⟩) (room : p.env.gas < fuel) :
    LocalCreate.drive entry fuel p = Gate.rejected entry p 24 := by
  have pre := first ok img cpu
  rw [ite_eq_left rfl] at pre
  refine pre.revert ?_ (by simp) room
  rw [img]
  simp only [check, Bool.and_eq_true] at ok
  exact GuardSlot.denial ok.1.1.2

private theorem follow {u : EVM.Frame} (h : image p = code) :
    image (next p a u p.journal) = code := h

private theorem route (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[addr.val,key],mem⟩)
    (nz : addr.val ≠ 0) (warm : p.journal.warm addr = true) :
    LocalCreate.Segment p 138 ⟨if (p.journal.ledger.code addr).length = 0 then
      GuardSlot.target code (second code pc+3) else after code pc,[addr.val,key],mem⟩ := by
  have pre := first ok img cpu
  rw [ite_eq_right nz] at pre
  simp only [check, Region.sees, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_,⟨d,size,z,_⟩⟩,branch⟩ := ok
  let q := next p 19 ⟨second code pc,[addr.val,key],mem⟩ p.journal
  have before := pre.trans (LocalCreate.Segment.pure (p := q) (dup d) img rfl)
  let r := next p 22 ⟨second code pc+1,[addr.val,addr.val,key],mem⟩ p.journal
  have op : opcode r = 0x3b := by
    change ((image p)[second code pc+1]?.getD 0).toNat = _
    rw [img,size]
  have read := before.trans (ext (p := r) (addr := addr) (key := key) op rfl warm)
  let t := next p 122 ⟨second code pc+2,[(p.journal.ledger.code addr).length,addr.val,key],mem⟩
    p.journal
  have ti : image t = code := follow img
  have last := LocalCreate.Segment.pure (p := t) (code := code)
    (test (a := (p.journal.ledger.code addr).length)
      (b := addr.val) (key := key) (mem := mem) z branch) ti rfl
  exact read.trans last

/-- The zero-length result can be a successful deployment. It still reverts
    the enclosing frame, including the creator's nonce increment. -/
theorem empty (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[addr.val,key],mem⟩)
    (nz : addr.val ≠ 0) (warm : p.journal.warm addr = true)
    (blank : p.journal.ledger.code addr = []) (room : p.env.gas < fuel) :
    LocalCreate.drive entry fuel p = Gate.rejected entry p 143 := by
  have pre := route ok img cpu nz warm
  simp only [blank,List.length_nil,↓reduceIte] at pre
  refine pre.revert ?_ (by simp) room
  rw [img]
  exact GuardSlot.denial (Bool.and_eq_true_iff.mp ok).2

theorem success (ok : check code pc = true)
    (img : image p = code) (cpu : p.cpu = ⟨pc,[addr.val,key],mem⟩)
    (nz : addr.val ≠ 0) (warm : p.journal.warm addr = true)
    (deployed : p.journal.ledger.code addr ≠ []) (room : p.env.gas < fuel)
    {result : Option Outcome}
    (tail : 138 ≤ p.env.gas → ∀ n, p.env.gas - 138 < n →
      LocalCreate.drive entry n (next p 138 ⟨after code pc,[addr.val,key],mem⟩ p.journal) = result) :
    LocalCreate.drive entry fuel p =
      if p.env.gas < 138 then some ⟨entry,.exception,0,p.observations⟩ else result := by
  have pre := route ok img cpu nz warm
  rw [ite_eq_right (mt List.length_eq_zero_iff.mp deployed)] at pre
  exact pre room tail

end FormalEVM.IR.Auto.CheckCreated
