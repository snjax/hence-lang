import FormalEVM.IR.Checked.Update.Front
import FormalEVM.IR.Checked.Stack

/-! Relocatable branches for necessary argument conditions. Neither a
    successful preflight nor a failed branch reads memory or storage. -/
namespace FormalEVM.IR.Checked.Update.Filter
open EVM IR.Region

def advance (reject pc : Nat) : Guard → Nat
  | .different _ _ => pc+4+size reject+1
  | .bits _ _ => pc+5+size reject+1

def stop (reject : Nat) : Nat → List Guard → Nat
  | pc, [] => pc
  | pc, g::gs => stop reject (advance reject pc g) gs

def cost (args : List Nat) (reject : Nat) : List Guard → Nat
  | [] => 0
  | g::gs => 3+(3+(3+(pushFee reject+10))) +
    if Guard.accepts args g then cost args reject gs else 0

def check (c : Bytes) (reject count pc : Nat) : Guard → Bool
  | .different k j =>
    decide (k < count ∧ j < count ∧ j < 15) &&
    sees c pc [.op (k+128),.op (j+1+128),.op 0x14,.lit (size reject) reject,.op 0x57]
  | .bits k n => decide (k < count) &&
    sees c pc [.op (k+128),.lit 1 n,.op 0x1c,.lit (size reject) reject,.op 0x57]

def checks (c : Bytes) (reject count : Nat) : Nat → List Guard → Bool
  | _, [] => true
  | pc, g::gs => check c reject count pc g && checks c reject count (advance reject pc g) gs

private theorem shr {x n : Nat} : x >>> n = 0 ↔ x < 2^n := by
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨fun h => Decidable.byContradiction fun ge => ?_, Nat.div_eq_of_lt⟩
  exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_gt ge) (Nat.pow_pos (by omega))) h

private theorem ne {x y : Nat} : flag (y = x) = 0 ↔ x ≠ y := by
  unfold flag
  split <;> simp_all [eq_comm]

variable {c : Bytes} {i : Input} {pc ret reject count : Nat} {args : List Nat}

theorem one {g : Guard} (ok : check c reject count pc g = true)
    (arm : reject ∈ jumpdests c) (len : args.length = count) (room : count ≤ 16) :
    Path c i ⟨pc,args++[ret],[]⟩ (3+(3+(3+(pushFee reject+10))))
      ⟨if Guard.accepts args g then advance reject pc g else reject,args++[ret],[]⟩ := by
  cases g with
  | different k j =>
    simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,lt',room'⟩,a,b,r,⟨x,y⟩,jump,_⟩ := ok
    refine Path.cons (duplicate (xs:=args) (k:=k+1) a (by omega) (by omega)) (by simp;omega) ?_
    refine Path.cons (duplicate (xs:=args[k]?.getD 0::args) (k:=j+2) b (by omega)
      (by simp;omega)) (by simp;omega) ?_
    refine Path.cons (g:=3) (b:=⟨pc+3,flag (args[j]?.getD 0 = args[k]?.getD 0)::(args++[ret]),[]⟩)
      ?_ (by simp;omega) ?_
    · simp only [step,List.cons_append,r]; rfl
    simp only [Guard.accepts,decide_eq_true_eq,advance,← ne]
    exact test (by simp;omega) x y jump arm
  | bits k n =>
    simp only [check,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨lt,a,⟨u,v⟩,r,⟨x,y⟩,jump,_⟩ := ok
    refine Path.cons (duplicate (xs:=args) (k:=k+1) a (by omega) (by omega)) (by simp;omega) ?_
    refine Path.cons (Proof.Steps.push1 u v) (by simp;omega) ?_
    refine Path.cons (g:=3) (b:=⟨pc+4,(args[k]?.getD 0 >>> n)::(args++[ret]),[]⟩)
      ?_ (by simp;omega) ?_
    · simp only [step,List.cons_append,r]; rfl
    simp only [Guard.accepts,decide_eq_true_eq,advance,← shr]
    exact test (by simp;omega) x y jump arm

theorem branch {gs : List Guard} (ok : checks c reject count pc gs = true)
    (arm : reject ∈ jumpdests c) (len : args.length = count) (room : count ≤ 16) :
    Path c i ⟨pc,args++[ret],[]⟩ (cost args reject gs)
      ⟨if gs.all (Guard.accepts args) then stop reject pc gs else reject,args++[ret],[]⟩ := by
  induction gs generalizing pc with
  | nil => simp only [List.all_nil,stop,cost,↓reduceIte]; exact .refl _
  | cons g gs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have step := one (i:=i) (ret:=ret) first arm len room
    by_cases h : Guard.accepts args g
    · rw [ite_eq_left h] at step
      simp only [cost,h,↓reduceIte,List.all_cons,Bool.true_and,stop]
      exact step.trans (ih rest)
    · rw [ite_eq_right h] at step
      simpa [cost,h] using step

end FormalEVM.IR.Checked.Update.Filter
