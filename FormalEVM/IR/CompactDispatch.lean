import FormalEVM.IR.CompactSize
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.IR.Region.Compact
open EVM
set_option maxHeartbeats 600000

variable {c : Bytes} {pc dest value x : Nat} {i : Input}

/-- Ordinary arms jump to the preceding JUMPDEST. The terminal arm uses
    XOR and falls through on equality, omitting one landing pad. -/
def arm (c : Bytes) (pc tag dest : Nat) (terminal : Bool) :=
  sees c pc [.op 0x80,.lit 4 tag,.op (if terminal then 0x18 else 0x14),.lit 1 dest,.op 0x57] &&
    decide (dest ∈ jumpdests c)

private theorem compareArm {terminal : Bool} (h : arm c pc value dest terminal = true) :
    Path c i ⟨pc,[x],[]⟩ 22
      ⟨if (x = value) = (terminal = false) then dest else pc+10,[x],[]⟩ := by
  simp only [arm,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,⟨b,v⟩,d,⟨f,u⟩,j,_⟩,ok⟩ := h
  refine Path.first (g := 3) (b := ⟨pc+1,[x,x],[]⟩) ?_ (by simp) ?_
  · simp only [step,a]; rfl
  refine Path.first (Proof.Steps.push4 b v) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨pc+7,[if terminal then value ^^^ x else flag (value = x),x],[]⟩)
    ?_ (by simp) ?_
  · cases terminal <;> simp only [step,d] <;> rfl
  refine Path.first (Proof.Steps.push1 f u) (by simp) ?_
  refine Path.first (Proof.Steps.conditional j ok) (by simp) ?_
  cases terminal <;> by_cases eq : value = x
  · simp [flag,eq]; exact .refl _
  · simp [flag,eq,Ne.symm eq]; exact .refl _
  · simp [eq]; exact .refl _
  · simp [Proof.xor_zero,eq,Ne.symm eq]; exact .refl _

variable {α : Type} (tag target : α → Nat)

/-- The fallback is a PC, which can be a shared read dispatcher or an
    optimized final arm. Body addresses designate the first actual opcode. -/
def chain (c : Bytes) (fallback : Nat) : Nat → List α → Bool
  | p, [] => decide (p = fallback)
  | p, m::ms => decide (0 < target m) && arm c p (tag m) (target m - 1) false &&
      chain c fallback (p+10) ms

theorem route (ms : List α) (h : chain tag target c dest pc ms = true) :
    ∃ fee, Path c i ⟨pc,[x],[]⟩ fee
      ⟨((lookup tag x ms).map target).getD dest,[x],[]⟩ := by
  induction ms generalizing pc with
  | nil =>
    simp only [chain,decide_eq_true_eq] at h
    subst pc
    exact ⟨0,.refl _⟩
  | cons m ms ih =>
    obtain ⟨a,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨pos,branch⟩ := Bool.and_eq_true_iff.mp a
    have p := compareArm (i := i) (x := x) branch
    by_cases eq : x = tag m
    · have arrived := atJumpdest (x := x) (i := i)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp branch).2)
      simp only [eq,↓reduceIte] at p arrived
      rw [Nat.sub_add_cancel (of_decide_eq_true pos : 0 < target m)] at arrived
      refine ⟨22+1,?_⟩
      simpa [lookup,eq] using p.trans arrived
    · obtain ⟨fee,tail⟩ := ih more
      simp [eq] at p
      exact ⟨22+fee,by simpa [lookup,eq] using p.trans tail⟩

def finish (c : Bytes) (pc fail : Nat) (m : α) :=
  arm c pc (tag m) fail true && decide (target m = pc+10)

theorem terminal {m : α} (h : finish tag target c pc dest m = true) :
    Path c i ⟨pc,[x],[]⟩ 22
      ⟨if x = tag m then target m else dest,[x],[]⟩ := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  rw [of_decide_eq_true b]
  have p := compareArm (i := i) (x := x) a
  by_cases eq : x = tag m <;> simpa [eq] using p

end FormalEVM.IR.Region.Compact
