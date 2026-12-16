import FormalEVM.IR.Auto.Batch.Guard

/-! Constructor preconditions over selected ABI words. The ABI width and
canonical-address checks can run first. Every selected word is fetched
from the original memory, so a failed check reaches the shared denial
block before the store sequence with no memory or storage changes. -/
namespace FormalEVM.IR.Auto.Batch.Nonzero
open EVM Region

def rejectZero : List Insn := [.op 0x15, .lit 1 denial, .op 0x57]

def guards (c : Bytes) (offset arity : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | k :: ks, pc => decide (k < arity) && site c pc (fetch (offset + 32*k)) &&
    site c (pc+4) rejectZero && guards c offset arity ks (pc+8)

def after : List Nat → Nat → Nat
  | [], pc => pc
  | _ :: ks, pc => after ks (pc+8)

def clean (indices args : List Nat) : Bool :=
  indices.all fun k => args[k]?.getD 0 != 0

/-- The first zero stops execution. Later guards are not charged. -/
def checks : List Nat → List Nat → Nat
  | [], _ => 0
  | k :: ks, args => if args[k]?.getD 0 = 0 then 22 else 22 + checks ks args

variable {c : Bytes} {pc n x : Nat} {i : Input} {indices : List Nat}

theorem rejectZeroAt {m : Bytes} (ok : sees c pc rejectZero = true)
    (dest : denial ∈ jumpdests c) :
    Path c i ⟨pc,[x],m⟩ 16 ⟨if x = 0 then denial else pc+4,[],m⟩ := by
  simp only [rejectZero,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨z,⟨p,d⟩,j,_⟩ := ok
  refine Path.first (g := 3) (b := ⟨pc+1,[flag (x = 0)],m⟩) ?_ (by simp) ?_
  · simp only [step,z]
  refine Path.first (g := 3) (b := ⟨pc+3,[denial,flag (x = 0)],m⟩)
    (Proof.Steps.push1 p d) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  rw [Proof.Steps.conditional j dest]
  by_cases h : x = 0 <;> simp [flag,h]

theorem screen {rt suffix : Bytes} (data : Bytes)
    (ok : guards c rt.length n indices pc = true)
    (dest : denial ∈ jumpdests (c ++ suffix)) (len : data.length = 32*n) :
    Path (c ++ suffix) i ⟨pc,[],rt ++ data⟩ (checks indices (decode n data))
      ⟨if clean indices (decode n data) then after indices pc else denial,[],rt ++ data⟩ := by
  induction indices generalizing pc with
  | nil => exact .refl _
  | cons k ks ih =>
    simp only [guards,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨valid,load⟩,test⟩,tail⟩ := ok
    have fit : rt.length + 32*k + 32 ≤ (rt ++ data).length := by
      rw [List.length_append,len]; omega
    have start := fetchAt (i := i) (site.append load suffix) fit
    rw [← List.drop_drop,List.drop_left,← decodeAt data valid] at start
    have path := start.trans (rejectZeroAt (site.append test suffix) dest)
    by_cases bad : (decode n data)[k]?.getD 0 = 0
    · rw [ite_eq_left bad] at path
      simpa [checks,clean,bad] using path
    · rw [ite_eq_right bad] at path
      simpa [checks,clean,bad,after] using path.trans (ih tail)

end FormalEVM.IR.Auto.Batch.Nonzero
