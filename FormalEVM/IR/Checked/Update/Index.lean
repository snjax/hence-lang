import FormalEVM.IR.Checked.Update.Body

/-! Reject negative or noncanonical int128 values before a Nat expression
    can see them. The checks read the existing ABI argument stack, including
    in larger images with two-byte jump destinations. -/
namespace FormalEVM.IR.Checked.Update.Index
open EVM IR.Region

def checks (c : Bytes) (reject count : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | pc, k::ks => decide (k < count) &&
    sees c pc [.op (k+128),.lit 1 127,.op 0x1c,.lit (size reject) reject,.op 0x57] &&
    checks c reject count (pc+5+size reject+1) ks

def stop (reject : Nat) : Nat → List Nat → Nat
  | pc, [] => pc
  | pc, _::ks => stop reject (pc+5+size reject+1) ks

def cost (args : List Nat) (reject : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => 3+(3+(3+(pushFee reject+10))) +
    if args[k]?.getD 0 < 2^127 then cost args reject ks else 0

variable {c : Bytes} {i : Input} {pc ret reject count : Nat} {args ks : List Nat}

private theorem shr {n : Nat} : n >>> 127 = 0 ↔ n < 2^127 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem branch (ok : checks c reject count pc ks = true) (arm : reject ∈ jumpdests c)
    (len : args.length = count) (room : count ≤ 16) :
    Path c i ⟨pc,args++[ret],[]⟩ (cost args reject ks)
      ⟨if ks.all (fun k => decide (args[k]?.getD 0 < 2^127))
       then stop reject pc ks else reject,args++[ret],[]⟩ := by
  induction ks generalizing pc with
  | nil => simp only [List.all_nil,stop,cost,↓reduceIte]; exact .refl _
  | cons k ks ih =>
    simp only [checks,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,d,⟨u,v⟩,r,⟨x,y⟩,j,_⟩,rest⟩ := ok
    have one : Path c i ⟨pc,args++[ret],[]⟩ (3+(3+(3+(pushFee reject+10))))
        ⟨if args[k]?.getD 0 < 2^127 then pc+5+size reject+1 else reject,args++[ret],[]⟩ := by
      refine Path.cons (duplicate (xs:=args) (k:=k+1) d (by omega) (by omega)) (by simp;omega) ?_
      refine Path.cons (Proof.Steps.push1 u v) (by simp;omega) ?_
      refine Path.cons (g:=3) (b:=⟨pc+4,(args[k]?.getD 0 >>> 127)::(args++[ret]),[]⟩)
        ?_ (by simp;omega) ?_
      · simp only [step,List.cons_append,r]; rfl
      simp only [← shr]
      exact test (by simp;omega) x y j arm
    simp only [cost,List.all_cons,stop,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : args[k]?.getD 0 < 2^127
    · rw [ite_eq_left h] at one
      simp only [h,↓reduceIte,true_and]
      exact one.trans (ih rest)
    · rw [ite_eq_right h] at one
      simpa only [h,↓reduceIte,false_and,Nat.add_zero] using one

end FormalEVM.IR.Checked.Update.Index
