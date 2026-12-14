import FormalEVM.Proof.Account.Code
import FormalEVM.Proof.Library
import FormalEVM.EVM.Storage

namespace FormalEVM.Proof.Account
open EVM
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

variable {r w : Nat} {b : Bytes}

def sig (i : Input) := read 4 i.data
def invalid (i : Input) := i.value ||| flag (i.data.length < 36)
def miss (r : Nat) (i : Input) :=
  (x i >>> 160) ||| ((r ^^^ sig i) ||| invalid i)

theorem invalid_iff (i : Input) :
    invalid i = 0 ↔ i.value = 0 ∧ 36 ≤ i.data.length := by
  simp only [invalid,Nat.or_eq_zero_iff,flag_zero,Nat.not_lt]

theorem miss_iff (r : Nat) (i : Input) :
    miss r i = 0 ↔ i.value = 0 ∧ 36 ≤ i.data.length ∧ sig i = r ∧ x i < 2^160 := by
  simp only [miss,Nat.or_eq_zero_iff,invalid_iff,xor_zero,Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff,show ¬(2:Nat)^160 = 0 by decide,false_or]
  grind

private theorem encoded {s : Nat} (h : s < 2^32) : read 4 (write 4 s) = s :=
  (read_write 4 s).trans (Nat.mod_eq_of_lt h)

private theorem branch {code : Bytes} {i : Input} {pc target cond : Nat} {stk : List Nat}
    (op : (code[pc]?.getD 0).toNat = 0x57)
    (dst : target ∈ jumpdests code) :
    step code i ⟨pc,target::cond::stk,[]⟩ =
      .next 10 ⟨if cond = 0 then pc+1 else target,stk,[]⟩ := by
  simp only [step, op, ite_eq_left dst]
  split <;> rfl

theorem route (i : Input) (fits : w < 2^32) (dest : 53 ∈ jumpdests (image r w b)) :
    Path (image r w b) i {} 49
      ⟨if sig i = w then 53 else 23,[invalid i,x i],[]⟩ := by
  refine Path.first (g := 3) (b := ⟨2,[4],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨3,[x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[36,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨6,[i.data.length,36,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨7,[flag (i.data.length < 36),x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨8,[i.value,flag (i.data.length < 36),x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 2) (b := ⟨10,[0,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨11,[read 32 i.data,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨13,[224,read 32 i.data,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨14,[sig i,invalid i,x i],[]⟩)
    (by unfold sig; rw [← selector]; rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨19,[w,sig i,invalid i,x i],[]⟩) ?_ (by simp) ?_
  · conv => rhs; rw [← encoded fits]
    rfl
  refine Path.first (g := 3) (b := ⟨20,[flag (w = sig i),invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨22,[53,flag (w = sig i),invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if sig i = w then 53 else 23,[invalid i,x i],[]⟩)
    ?_ (by simp) (.refl _)
  rw [branch rfl dest]
  by_cases h : sig i = w
  · have yes : ¬ flag (w = sig i) = 0 := fun z => (flag_zero _).mp z h.symm
    rw [ite_eq_left h,ite_eq_right yes]
  · rw [ite_eq_right h,ite_eq_left ((flag_zero _).mpr (Ne.symm h))]

theorem writeGate (i : Input) (dest : 49 ∈ jumpdests (image r w b)) :
    Path (image r w b) i ⟨53,[invalid i,x i],[]⟩ 14
      ⟨if invalid i = 0 then 57 else 49,[x i],[]⟩ := by
  refine Path.first (g := 1) (b := ⟨54,[invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨56,[49,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if invalid i = 0 then 57 else 49,[x i],[]⟩)
    ?_ (by simp) (.refl _)
  exact branch rfl dest

theorem readGate (i : Input) (fits : r < 2^32) (dest : 49 ∈ jumpdests (image r w b)) :
    Path (image r w b) i ⟨23,[invalid i,x i],[]⟩ 45
      ⟨if miss r i = 0 then 43 else 49,[x i],[]⟩ := by
  let tag := r ^^^ sig i
  let bad := tag ||| invalid i
  refine Path.first (g := 2) (b := ⟨24,[0,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨25,[read 32 i.data,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨27,[224,read 32 i.data,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨28,[sig i,invalid i,x i],[]⟩)
    (by unfold sig; rw [← selector]; rfl) (by simp) ?_
  refine Path.first (g := 3) (b := ⟨33,[r,sig i,invalid i,x i],[]⟩) ?_ (by simp) ?_
  · conv => rhs; rw [← encoded fits]
    rfl
  refine Path.first (g := 3) (b := ⟨34,[tag,invalid i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨35,[bad,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨36,[x i,bad,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨38,[160,x i,bad,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨39,[x i >>> 160,bad,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨40,[miss r i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨42,[49,miss r i,x i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 10) (b := ⟨if miss r i = 0 then 43 else 49,[x i],[]⟩)
    ?_ (by simp) (.refl _)
  exact branch rfl dest

end FormalEVM.Proof.Account
