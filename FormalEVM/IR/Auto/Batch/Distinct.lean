import FormalEVM.IR.Auto.Batch.Guard

/-! Ordered comparisons of constructor words. Stop at the first equal pair,
before any storage writes. Each side reads the original ABI buffer. -/
namespace FormalEVM.IR.Auto.Batch.Distinct
open EVM Region

abbrev Pairs := List (Nat × Nat)
def rejectEqual : List Insn := [.op 0x14, .lit 1 denial, .op 0x57]

def guards (c : Bytes) (offset arity : Nat) : Pairs → Nat → Bool
  | [], _ => true
  | (a,b) :: rest, pc => decide (a < arity ∧ b < arity) &&
    site c pc (fetch (offset + 32*a)) && site c (pc+4) (fetch (offset + 32*b)) &&
    site c (pc+8) rejectEqual && guards c offset arity rest (pc+12)

def after : Pairs → Nat → Nat
  | [], pc => pc
  | _ :: rest, pc => after rest (pc+12)

def clean (pairs : Pairs) (args : List Nat) : Bool :=
  pairs.all fun (a,b) => args[a]?.getD 0 != args[b]?.getD 0

def checks : Pairs → List Nat → Nat
  | [], _ => 0
  | (a,b) :: rest, args =>
    if args[a]?.getD 0 = args[b]?.getD 0 then 28 else 28 + checks rest args

variable {c : Bytes} {pc n x y : Nat} {i : Input} {indices : Pairs}

theorem rejectEqualAt {m : Bytes} (ok : sees c pc rejectEqual = true)
    (dest : denial ∈ jumpdests c) :
    Path c i ⟨pc,[y,x],m⟩ 16 ⟨if y = x then denial else pc+4,[],m⟩ := by
  simp only [rejectEqual,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨z,⟨p,d⟩,j,_⟩ := ok
  refine Path.first (g := 3) (b := ⟨pc+1,[flag (y = x)],m⟩) ?_ (by simp) ?_
  · simp only [step,z]
  refine Path.first (g := 3) (b := ⟨pc+3,[denial,flag (y = x)],m⟩)
    (Proof.Steps.push1 p d) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  rw [Proof.Steps.conditional j dest]
  by_cases h : y = x <;> simp [flag,h]

theorem screen {rt suffix : Bytes} (data : Bytes)
    (ok : guards c rt.length n indices pc = true)
    (dest : denial ∈ jumpdests (c ++ suffix)) (len : data.length = 32*n) :
    Path (c ++ suffix) i ⟨pc,[],rt ++ data⟩ (checks indices (decode n data))
      ⟨if clean indices (decode n data) then after indices pc else denial,[],rt ++ data⟩ := by
  induction indices generalizing pc with
  | nil => exact .refl _
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    simp only [guards,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨va,vb⟩,loadA⟩,loadB⟩,test⟩,tail⟩ := ok
    have first := fetchAt (m := rt ++ data) (i := i) (site.append loadA suffix)
      (by rw [List.length_append,len]; omega)
    have second := fetchOn (m := rt ++ data) (i := i) [(decode n data)[a]?.getD 0]
      (by simp) (site.append loadB suffix) (by rw [List.length_append,len]; omega)
    rw [← List.drop_drop,List.drop_left,← decodeAt data va] at first
    rw [← List.drop_drop,List.drop_left,← decodeAt data vb] at second
    have path := (first.trans second).trans (rejectEqualAt (site.append test suffix) dest)
    by_cases bad : (decode n data)[a]?.getD 0 = (decode n data)[b]?.getD 0
    · rw [ite_eq_left bad.symm] at path
      simpa [checks,clean,bad] using path
    · rw [ite_eq_right (Ne.symm bad)] at path
      simp only [checks,clean,List.all_cons,Bool.and_eq_true,bne_iff_ne,ne_eq,bad,not_false_eq_true,true_and,↓reduceIte,after]
      exact path.trans (ih tail)

end FormalEVM.IR.Auto.Batch.Distinct
