import FormalEVM.V1.CallProof

/- Post-CALL block shared by all four V1 transfer sites. The bytecode tests
   status, at least one full result word and exactly canonical true. -/
namespace FormalEVM.V1
open EVM
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

inductive Position : Nat → Prop where
  | seedA : Position 333
  | seedB : Position 373
  | collect : Position 632
  | send : Position 672

namespace Position
variable {pc : Nat} {m : Bytes} {xs : List Nat} {ok len word : Nat}

theorem callOp (pos : Position pc) : (code[pc]?.getD 0).toNat = 0xf1 := by
  cases pos <;> rfl

theorem sizeOp (pos : Position pc) : (code[pc+4]?.getD 0).toNat = 0x3d := by
  cases pos <;> rfl

theorem status (pos : Position pc) (i : Input) (bound : xs.length ≤ 6) :
    EVM.Path code i ⟨pc+1,ok::xs,m⟩ 6 ⟨pc+4,32::flag (ok = 0)::xs,m⟩ := by
  refine .first (g := 3) (b := ⟨pc+2,flag (ok = 0)::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+4,32::flag (ok = 0)::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  exact .refl _

private theorem loaded (h : m.length = 128) : put m 0 (slice m 0 32) = m := by
  have len := show (m.take 32).length = 32 by simp [h]
  have used : slice m 0 32 = m.take 32 := by simp [slice,h]
  have nonempty : (m.take 32).isEmpty = false := by simp; intro empty; simp [empty] at h
  rw [used,put,nonempty]
  simp only [Bool.false_eq_true,↓reduceIte,slice,List.take_zero,List.length_nil,Nat.sub_self,
    List.replicate_zero,List.append_nil,List.nil_append,len,Nat.zero_add,List.take_append_drop]

private theorem loadOp (pos : Position pc) (i : Input) (ok : m.length = 128) :
    EVM.step code i ⟨pc+8,0::xs,m⟩ = .next 3 ⟨pc+9,EVM.read 32 m :: xs,m⟩ := by
  have op : (code[pc+8]?.getD 0).toNat = 0x51 := by cases pos <;> rfl
  simp only [EVM.step,op,List.drop_zero,loaded ok,expand,ok]
  rfl

private theorem branchOp (pos : Position pc) (i : Input) (condition : Nat) :
    EVM.step code i ⟨pc+15,58::condition::xs,m⟩ =
      .next 10 ⟨if condition = 0 then pc+16 else 58,xs,m⟩ := by
  have op : (code[pc+15]?.getD 0).toNat = 0x57 := by cases pos <;> rfl
  have dest : 58 ∈ jumpdests code := by rw [destinations]; decide
  simp only [EVM.step,op,ite_eq_left dest]
  split <;> rfl

def bad (ok len word : Nat) :=
  (1 ^^^ word) ||| (flag (len < 32) ||| flag (ok = 0))

def destination (pc ok len word : Nat) := if bad ok len word = 0 then pc+16 else 58

theorem response (pos : Position pc) (i : Input) (bound : xs.length ≤ 6) (size : m.length = 128) :
    EVM.Path code i ⟨pc+5,len::32::flag (ok = 0)::xs,m⟩ 33
      ⟨destination pc ok len (EVM.read 32 m),xs,m⟩ := by
  let fail := flag (len < 32) ||| flag (ok = 0)
  let value := EVM.read 32 m
  refine .first (g := 3) (b := ⟨pc+6,flag (len < 32)::flag (ok = 0)::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+7,fail::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 2) (b := ⟨pc+8,0::fail::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+9,value::fail::xs,m⟩)
    (pos.loadOp i size) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+11,1::value::fail::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+12,(1 ^^^ value)::fail::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+13,bad ok len value::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 3) (b := ⟨pc+15,58::bad ok len value::xs,m⟩)
    (by cases pos <;> rfl) (by simp; omega) ?_
  refine .first (g := 10) (b := ⟨destination pc ok len value,xs,m⟩)
    (pos.branchOp i _) (by simp; omega) ?_
  exact .refl _

theorem accept : bad ok len word = 0 ↔ ok ≠ 0 ∧ 32 ≤ len ∧ word = 1 := by
  rw [bad,Nat.or_eq_zero_iff,Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero,Proof.flag_zero]
  omega

end Position
end FormalEVM.V1
