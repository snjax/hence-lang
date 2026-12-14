import FormalEVM.IR.Auto.Batch.Load

namespace FormalEVM.IR.Auto.Batch
open EVM Region

def narrow : List Insn := [.lit 1 160, .op 0x1c, .lit 1 denial, .op 0x57]

def guards (c : Bytes) : List DSL.Ty → Nat → Nat → Bool
  | [], _, _ => true
  | .uint :: ts, pc, off => guards c ts pc (off+32)
  | .address :: ts, pc, off => site c pc (fetch off) &&
    site c (pc+4) narrow && guards c ts (pc+10) (off+32)
  | _ :: _, _, _ => false

def after : List DSL.Ty → Nat → Nat
  | [], pc => pc
  | .address :: ts, pc => after ts (pc+10)
  | _ :: ts, pc => after ts pc

/-- Only executed checks are charged on the first noncanonical address. -/
def checks : List DSL.Ty → List Nat → Nat
  | .uint :: ts, _::args => checks ts args
  | .address :: ts, x::args => if x < 2^160 then 25 + checks ts args else 25
  | _, _ => 0

variable {c : Bytes} {pc off x : Nat} {i : Input}

theorem narrowAt {m : Bytes} (ok : sees c pc narrow = true) (dest : denial ∈ jumpdests c) :
    Path c i ⟨pc,[x],m⟩ 19 ⟨if x < 2^160 then pc+6 else denial,[],m⟩ := by
  simp only [narrow,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,w⟩,shr,⟨b,d⟩,j,_⟩ := ok
  refine Path.first (g := 3) (b := ⟨pc+2,[160,x],m⟩) (Proof.Steps.push1 a w) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨pc+3,[x >>> 160],m⟩) ?_ (by simp) ?_
  · simp only [step,shr]
  refine Path.first (g := 3) (b := ⟨pc+5,[denial,x >>> 160],m⟩)
    (Proof.Steps.push1 b d) (by simp) ?_
  refine Path.first (g := 10) ?_ (by simp) (.refl _)
  have ok : (x >>> 160 = 0) ↔ x < 2^160 := by
    simp [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  simpa only [ok] using (Proof.Steps.conditional
    (i := i) (s := []) (mem := m) (x := x >>> 160) j dest)

theorem decode_cons {n data} :
    decode (n+1) data = read 32 data :: decode n (data.drop 32) := rfl

theorem screen {ts : List DSL.Ty} {m data : Bytes} (suffix : Bytes)
    (ok : guards c ts pc off = true) (dest : denial ∈ jumpdests (c ++ suffix))
    (part : m.drop off = data) (len : data.length = 32 * ts.length) :
    let args := decode ts.length data
    Path (c ++ suffix) i ⟨pc,[],m⟩ (checks ts args)
      ⟨if clean ts args then after ts pc else denial,[],m⟩ := by
  induction ts generalizing pc off data with
  | nil => exact .refl _
  | cons t ts ih =>
    have fit : off+32 ≤ m.length := by rw [←part,List.length_drop] at len; simp at len; omega
    have tail : m.drop (off+32) = data.drop 32 := by rw [←part,List.drop_drop]
    have rest : (data.drop 32).length = 32*ts.length := by rw [List.length_drop,len,List.length_cons]; omega
    dsimp only
    rw [List.length_cons,decode_cons,clean_cons]
    cases t with
    | uint =>
      have bound : read 32 data < 2^256 := read_lt 32 data
      simp only [DSL.Ty.fits,decide_eq_true bound,Bool.true_and,checks,after]
      exact ih ok tail rest
    | address =>
      simp only [guards,Bool.and_eq_true] at ok
      have step := fetchAt (i := i) (site.append ok.1.1 suffix) fit
      rw [part] at step
      have test := step.trans (narrowAt (site.append ok.1.2 suffix) dest)
      by_cases small : read 32 data < 2^160
      · simp only [DSL.Ty.fits,decide_eq_true small,Bool.true_and,after,checks,ite_eq_left small]
        rw [ite_eq_left small] at test
        exact test.trans (ih ok.2 tail rest)
      · rw [ite_eq_right small] at test
        simp only [DSL.Ty.fits,decide_eq_false small,Bool.false_and,Bool.false_eq_true,
          ↓reduceIte,checks,ite_eq_right small]
        exact test
    | _ => simp [guards] at ok

end FormalEVM.IR.Auto.Batch
