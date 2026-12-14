import FormalEVM.IR.Ledger.Eval
import FormalEVM.DSL.Ledger.Portion

/- Checked lowering of arbitrary compositions of fractional allocations.
   Right-to-left evaluation keeps both denominator and old gross on stack. -/
namespace FormalEVM.IR.Ledger.Portions
open EVM Region Proof.Inventory.Boot DSL.Ledger
open Token (arg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def peak : Portion → Nat
  | .amount => 1
  | .rest x => peak x + 1
  | .fraction x _ _ => peak x + 2

def fee : Portion → Nat
  | .amount => 6
  | .rest x => fee x + 11
  | .fraction x _ _ => fee x + 16

def after (pc : Nat) : Portion → Nat
  | .amount => pc+3
  | .rest x => after pc x + 4
  | .fraction x none d => after (advance pc d) x + 1
  | .fraction x (some k) d => after (advance (advance pc d) k) x + 2

def gross (c : Bytes) (pc : Nat) := sees c pc [.lit 1 68,.op 0x35]

def check (c : Bytes) (pc : Nat) : Portion → Bool
  | .amount => gross c pc
  | .rest x => check c pc x && gross c (after pc x) && sees c (after pc x+3) [.op 3]
  | .fraction x none d =>
      let p := advance pc d
      literal c pc d && check c p x && sees c (after p x) [.op 4]
  | .fraction x (some k) d =>
      let p := advance (advance pc d) k
      literal c pc d && literal c (advance pc d) k && check c p x &&
        sees c (after p x) [.op 2] && sees c (after p x+1) [.op 4]

variable {c : Bytes} {i : Input} {e : Storage.Env} {st u : Storage.State}
  {g pc cap : Nat} {tail : List Nat}

theorem grossPath (h : gross c pc = true) (lim : tail.length < 1024) :
    Path c i ⟨pc,tail,[]⟩ 6 ⟨pc+3,arg i 68 :: tail,[]⟩ := by
  simp only [gross,sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,v⟩,b,_⟩ := h
  refine Path.first (Proof.Steps.push1 a v) (by simp;omega) ?_
  refine Path.first (g := 3) ?_ (by simp;omega) (.refl _)
  simp only [step,b]
  rfl

private theorem applyOp (op : Calc) {a b : Nat}
    (h : sees c pc [.op (Eval.opcode op)] = true) (lim : tail.length+1 ≤ 1024)
    (fits : op.apply a b < modulus) (sub : op = .sub → b ≤ a)
    (entry : Reached c i e st cap ⟨pc,a::b::tail,[]⟩ u) :
    Reached c i e st (cap+5) ⟨pc+1,op.apply a b :: tail,[]⟩ u := by
  obtain ⟨gas,small,p⟩ := Eval.combine (i := i) h lim fits sub
  exact (entry.fixed (Storage.Path.ofPure p)).relax (by omega)

private theorem positive (t : Portion) : 0 < peak t := by
  cases t <;> simp [peak]

theorem path {t : Portion} (safe : t.safe g = true) (valid : check c pc t = true)
    (amount : arg i 68 ≤ g) (lim : tail.length + peak t ≤ 1024)
    (entry : Reached c i e st cap ⟨pc,tail,[]⟩ u) :
    Reached c i e st (cap + fee t) ⟨after pc t,t.value (arg i 68) :: tail,[]⟩ u := by
  have word : arg i 68 < modulus := read_lt 32 _
  induction t generalizing pc tail cap with
  | amount => exact entry.fixed (Storage.Path.ofPure (grossPath valid (by simp [peak] at lim;omega)))
  | rest x ih =>
    rw [Portion.safe] at safe
    simp only [check,Bool.and_eq_true] at valid
    have pos := positive x
    rw [peak] at lim
    have a := ih safe valid.1.1 (by omega) entry
    have b := a.fixed (Storage.Path.ofPure (grossPath valid.1.2 (by simp;omega)))
    have r := applyOp .sub valid.2 (by simp;omega)
      (a := arg i 68) (b := x.value (arg i 68))
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) (fun _ => Portion.bound safe _) b
    exact r.relax (by rw [fee]; omega)
  | fraction x k d ih =>
    have small := Nat.lt_of_le_of_lt (Portion.bound safe (arg i 68)) word
    simp only [Portion.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
    have pos := positive x
    rw [peak] at lim
    cases k with
    | none =>
      simp only [check,Bool.and_eq_true] at valid
      have a := Eval.number valid.1.1 (by omega) entry
      have b := ih safe.1 valid.1.2 (by simp;omega) a
      simp [Portion.value] at small ⊢
      have r := applyOp .div valid.2 (tail := tail) (by omega)
        (a := x.value (arg i 68)) (b := d) small (by intro f;cases f) b
      exact r.relax (by rw [fee];omega)
    | some k =>
      simp only [check,Bool.and_eq_true] at valid
      have a := Eval.number valid.1.1.1.1 (by omega) entry
      have b := Eval.number valid.1.1.1.2 (by simp;omega) a
      have r := ih safe.1 valid.1.1.2 (by simp;omega) b
      have fits : x.value (arg i 68) * k < modulus :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k
          (Nat.le_trans (Portion.bound safe.1 _) amount)) safe.2.2.2.2
      have m := applyOp .mul valid.1.2 (tail := d::tail) (by simp;omega)
        (a := x.value (arg i 68)) (b := k) fits (by intro f;cases f) r
      have q := applyOp .div valid.2 (tail := tail) (by omega)
        (a := x.value (arg i 68)*k) (b := d) small (by intro f;cases f) m
      exact q.relax (by rw [fee];omega)

end FormalEVM.IR.Ledger.Portions
