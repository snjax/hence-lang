import FormalEVM.IR.Auto.Spec
import FormalEVM.IR.WordReturn

namespace FormalEVM.IR.Auto
open EVM

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {cap pc k x : Nat} {xs : List Nat} {f : Frame}

/-- One checked step, including the immediate, stack effect and gas. -/
theorem tick (p : Reached c i e s cap f t) (g next : Nat) (ys : List Nat)
    (h : step c i f = .next g ⟨next,ys,[]⟩) (limit : 0 < g ∧ ys.length ≤ 1024) :
    Reached c i e s (cap+(g+0)) ⟨next,ys,[]⟩ t :=
  p.fixed (Storage.Path.ofPure (.cons h limit (.refl _)))

theorem branch (p : Reached c i e s cap ⟨pc,k::x::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x57) (dst : k ∈ jumpdests c) (lim : xs.length ≤ 1022) :
    (x = 0 ∧ Reached c i e s (cap+10) ⟨pc+1,xs,[]⟩ t) ∨
    (x ≠ 0 ∧ Reached c i e s (cap+10) ⟨k,xs,[]⟩ t) := by
  have q := tick p 10 (if x = 0 then pc+1 else k) xs
    (Proof.Steps.conditional op dst) (by omega)
  by_cases h : x = 0
  · rw [ite_eq_left h] at q
    exact .inl ⟨h,q⟩
  rw [ite_eq_right h] at q
  exact .inr ⟨h,q⟩

theorem answer (p : Reached c i e s cap ⟨pc,[x],[]⟩ t) (op : wordReturn c pc = true) :
    Finished c i e s (cap+13) false (write 32 x) t :=
  p.reply (fee := 6) (tail := []) op rfl rfl (by simp [put, slice]) .refl

theorem uintArg (i : Input) (n : Nat) : read 32 (i.data.drop n) < 2^256 :=
  read_lt 32 _

theorem subWord {a b : Nat} (h : b ≤ a) (ha : a < modulus) :
    (a+modulus-b)%modulus = a-b := by
  rw [show a+modulus-b = a-b+modulus by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem uintOnly (m : DSL.Method) (h : ∀ ty ∈ m.inputs, ty = .uint) (i : Input) :
    m.toSignature.accepts (StaticABI.args m i) = true := by
  simp only [DSL.Signature.accepts,StaticABI.args,List.length_map,List.length_range,
    beq_self_eq_true,Bool.true_and,List.all_eq_true]
  rintro ⟨ty,n⟩ mem
  obtain ⟨first,second⟩ := List.of_mem_zip mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp second
  rw [h _ first]
  exact decide_eq_true (uintArg _ _)

end FormalEVM.IR.Auto
