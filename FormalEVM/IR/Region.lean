import FormalEVM.Proof.Steps
import FormalEVM.Proof.Segments

namespace FormalEVM.IR.Region
open EVM

/-- Constraints on a code region at any chosen PC. PUSH data are read with
    the same padding as the machine. Jump targets need a separate check. -/
inductive Insn
  | op (byte : Nat)
  | lit (width value : Nat)
  deriving Repr

def sees (c : Bytes) : Nat → List Insn → Bool
  | _, [] => true
  | pc, .op b :: tail =>
    decide ((c[pc]?.getD 0).toNat = b) && sees c (pc+1) tail
  | pc, .lit w v :: tail =>
    decide ((c[pc]?.getD 0).toNat = 95+w) &&
    decide (read w (c.drop (pc+1)) = v) && sees c (pc+1+w) tail

variable {c : Bytes} {i : Input} {pc k : Nat} {s : Storage.State} {e : Storage.Env}
  {xs : List Nat} {mem : Bytes}

theorem load (h : (c[pc]?.getD 0).toNat = 0x54) (lim : xs.length < 1024) :
    Storage.Plain c i e ⟨pc,k::xs,mem⟩ s (Storage.sloadCost (s.warm k))
      ⟨pc+1,s.current k::xs,mem⟩ (s.touch k) := by
  apply Storage.one
  · simp only [Storage.step, EVM.step, h]
    rfl
  · exact ⟨by unfold Storage.sloadCost; split <;> decide,lim⟩

def price (s : Storage.State) (e : Storage.Env) (k v : Nat) :=
  Storage.sstoreCost (s.warm k) (e.original k) (s.current k) v

theorem store {v : Nat} (h : (c[pc]?.getD 0).toNat = 0x55)
    (w : e.static = false) (lim : xs.length ≤ 1024) :
    Storage.Path c i e ⟨pc,k::v::xs,mem⟩ s (price s e k v) (max 2301 (price s e k v))
      ⟨pc+1,xs,mem⟩ (s.store e k v) := by
  apply Storage.guarded
  · simp only [Storage.step, EVM.step, h]
    change (if e.static then Storage.Action.exception else _) = _
    rw [w]
    rfl
  · exact ⟨by unfold price Storage.sstoreCost; repeat first | omega | split,lim⟩

theorem violation {v : Nat} (h : (c[pc]?.getD 0).toNat = 0x55) (w : e.static = true) :
    Storage.step c i e ⟨pc,k::v::xs,mem⟩ s = .exception := by
  simp only [Storage.step, EVM.step, h]
  change (if e.static then Storage.Action.exception else _) = _
  rw [w]
  rfl

/-- The same four-byte rollback arm can be shared by dispatch, ABI and business guards. -/
def reject (c : Bytes) (pc : Nat) :=
  sees c pc [.op 0x5b,.op 0x5f,.op 0x5f,.op 0xfd] && decide (pc ∈ jumpdests c)

def denied (s : Storage.State) (cost gas : Nat) : Storage.Outcome :=
  if gas < cost then (.exception,s) else (.done true [] (gas-cost),s)

theorem abort {t : Storage.State} (arm : reject c pc = true) (lim : xs.length ≤ 1022)
    (path : Storage.Plain c i e {} s k ⟨pc,xs,[]⟩ t) (gas : Nat) :
    Storage.run c i e gas s = denied s (k+5) gas := by
  simp only [reject,sees,Bool.and_eq_true,decide_eq_true_eq] at arm
  obtain ⟨⟨a,b,d,f,_⟩,_⟩ := arm
  have pre : Path c i ⟨pc,xs,[]⟩ 5 ⟨pc+3,0::0::xs,[]⟩ := by
    refine Path.first (g := 1) (b := ⟨pc+1,xs,[]⟩) ?_ (by simp; omega) ?_
    · simp only [step,a]
    refine Path.first (g := 2) (b := ⟨pc+2,0::xs,[]⟩) ?_ (by simp; omega) ?_
    · simp only [step,b]
    refine Path.first (g := 2) (b := ⟨pc+3,0::0::xs,[]⟩) ?_ (by simp; omega) (.refl _)
    simp only [step,d]
  exact Storage.stop (Storage.join path (Storage.Path.ofPure pre))
    (Storage.step_halt (by simp only [step,f]; rfl)) gas

end FormalEVM.IR.Region
