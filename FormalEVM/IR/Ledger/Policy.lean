import FormalEVM.IR.Ledger.PolicyOps

/- Ordered guard chains. The price includes exactly the executed prefix,
   up to and including the first rejected condition when there is one. -/
namespace FormalEVM.IR.Ledger.Policy
open EVM DSL.Ledger Proof.Inventory.Boot

variable {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State} {pc : Nat}

def next (pc : Nat) (g : Condition) := after (after pc g.right) g.left + width g.cmp

def endPC (pc : Nat) : List Condition → Nat
  | [] => pc
  | g :: gs => endPC (next pc g) gs

def check (c : Bytes) (pc : Nat) : List Condition → Bool
  | [] => true
  | g :: gs =>
    load c pc g.right && load c (after pc g.right) g.left &&
    comparison c (after (after pc g.right) g.left) g.cmp && check c (next pc g) gs

def charge (caller : Nat) (vs : List Nat) : List Condition → Nat
  | [] => 0
  | g :: gs =>
    cost g.right + cost g.left + price g.cmp +
      (if g.test caller vs then charge caller vs gs else 0)

private theorem cost_le (a : Operand) : cost a ≤ 6 := by
  cases a <;> simp [cost,pushFee] <;> split <;> decide

theorem bound (caller : Nat) (vs : List Nat) (gs : List Condition) :
    charge caller vs gs ≤ 31 * gs.length := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have := cost_le g.right
    have := cost_le g.left
    have : price g.cmp ≤ 19 := by cases g.cmp <;> decide
    simp only [charge,List.length_cons]; split <;> omega

theorem path (op : Op) (gs : List Condition) (q : Nat)
    (ok : gs.all (Condition.fits op.prototype.inputs.length) = true)
    (h : check c pc gs = true) (valid : 9 ∈ jumpdests c) :
    Storage.Plain c i e ⟨pc,[q],[]⟩ s (charge e.caller (args i op) gs)
      ⟨if gs.all (Condition.test e.caller (args i op)) then endPC pc gs else 9,[q],[]⟩ s := by
  induction gs generalizing pc with
  | nil => exact .refl _ _
  | cons g gs ih =>
    simp only [check,Bool.and_eq_true] at h
    simp only [List.all_cons,Condition.fits,Bool.and_eq_true] at ok
    have x := fetch (i := i) (s := s) (e := e) op g.right (xs := [q]) ok.1.2 h.1.1.1 (by simp)
    have y := fetch (i := i) (s := s) (e := e) op g.left
      (xs := [g.right.value e.caller (args i op),q]) ok.1.1 h.1.1.2 (by simp)
    have z := compare (i := i) g.cmp (g.left.value e.caller (args i op))
      (g.right.value e.caller (args i op)) q h.1.2 valid
    have one := Storage.join (Storage.join x y) (Storage.Path.ofPure z)
    simp only [charge,List.all_cons,endPC]
    have test : g.test e.caller (args i op) = false ∨
        g.test e.caller (args i op) = true := (Bool.eq_false_or_eq_true _).symm
    rcases test with pass | pass
    · simp only [pass, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.add_zero]
      unfold Condition.test at pass
      simp only [pass,Bool.false_eq_true,↓reduceIte] at one
      exact one
    · simp only [pass, ↓reduceIte, Bool.true_and]
      unfold Condition.test at pass
      simp only [pass,↓reduceIte] at one
      exact Storage.join one (ih ok.2 h.2)

end FormalEVM.IR.Ledger.Policy
