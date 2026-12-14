import FormalEVM.Proof.LibraryHash

namespace FormalEVM
open EVM

/-- Determinism at a fixed charge. A nonempty path consumes positive gas,
so an execution of that price cannot end at an earlier instruction. -/
theorem EVM.Path.same_end {code : Bytes} {i : Input} {a b c : Frame} {paid spent : Nat}
    (p : Path code i a paid b) (q : Path code i a spent c) (cost : paid = spent) : b = c := by
  induction p generalizing spent with
  | refl =>
    cases q with
    | refl => rfl
    | cons _ bound _ => omega
  | cons h bound _ ih =>
    cases q with
    | refl => omega
    | cons k _ rest =>
      rw [h] at k
      obtain ⟨rfl,rfl⟩ := Action.next.inj k
      exact ih rest (by omega)

namespace Proof.LibraryABI.Fast
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
variable {m : DSL.Method} {fragment : Bytes} {fee peak bad result : Nat}

/-- For stack reallocation, recover the arithmetic meaning of a concrete
fragment from its original inline proof. The new instructions are checked
separately against this result in the external entry point. -/
theorem checked (h : Inline m fragment fee peak) (i : Input)
    (p : Path fragment i ⟨0,[x i,y i],[]⟩ fee ⟨fragment.length,[bad,result],[]⟩) :
    Correct m.result (x i) (y i) bad result := by
  obtain ⟨e,v,ok,q⟩ := h.execute _ _ (xWord i) (yWord i) [] [] [] i [] (by simpa using h.fits.2)
  simp only [List.append_nil, List.nil_append, List.length_nil, Nat.zero_add] at q
  have eq := p.same_end q rfl
  cases eq
  exact ok

theorem plain (h : InlinePlain m fragment fee peak) (i : Input)
    (p : Path fragment i ⟨0,[x i,y i],[]⟩ fee ⟨fragment.length,[result],[]⟩) :
    Correct m.result (x i) (y i) 0 result := by
  obtain ⟨v,ok,q⟩ := h.execute _ _ (xWord i) (yWord i) [] [] [] i [] (by simpa using h.fits.2)
  simp only [List.append_nil, List.nil_append, List.length_nil, Nat.zero_add] at q
  have eq := p.same_end q rfl
  cases eq
  exact ok

theorem add (h : Inline m [129,1,144,129,16] 15 peak) (i : Input) :
    Correct m.result (x i) (y i) (flag (y i > (y i+x i)%modulus)) ((y i+x i)%modulus) := by
  apply checked h i
  let v := (y i + x i)%modulus
  refine Path.first (g := 3) (b := ⟨1,[y i,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[v,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨3,[y i,v],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[v,y i,v],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[flag (v < y i),v],[]⟩) rfl (by simp) ?_
  exact .refl _

theorem sub (h : Inline m [129,129,3,145,17] 15 peak) (i : Input) :
    Correct m.result (x i) (y i) (flag (y i > x i)) ((x i+modulus-y i)%modulus) := by
  apply checked h i
  let v := (x i + modulus - y i)%modulus
  refine Path.first (g := 3) (b := ⟨1,[y i,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[x i,y i,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨3,[v,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[y i,x i,v],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[flag (y i > x i),v],[]⟩) rfl (by simp) ?_
  exact .refl _

theorem div (h : Inline m [129,144,4,144,21] 17 peak) (i : Input) :
    Correct m.result (x i) (y i) (flag (y i = 0)) (x i / y i) := by
  apply checked h i
  let v := x i / y i
  refine Path.first (g := 3) (b := ⟨1,[y i,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[x i,y i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 5) (b := ⟨3,[v,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[y i,v],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[flag (y i = 0),v],[]⟩) rfl (by simp) ?_
  exact .refl _

/-- The optimized external fragment reads the two inputs in reverse order. -/
theorem average (h : InlinePlain m [129,129,22,145,24,96,1,28,1] 24 peak) (i : Input) :
    Correct m.result (x i) (y i) 0 ((((x i ^^^ y i) >>> 1)+(y i &&& x i))%modulus) := by
  rw [Nat.xor_comm (x i), Nat.and_comm (y i)]
  apply plain h i
  let a := x i &&& y i
  let b := y i ^^^ x i
  refine Path.first (g := 3) (b := ⟨1,[y i,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨2,[x i,y i,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨3,[a,x i,y i],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨4,[y i,x i,a],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨5,[b,a],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨7,[1,b,a],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨8,[b >>> 1,a],[]⟩) rfl (by simp) ?_
  refine Path.first (g := 3) (b := ⟨9,[((b >>> 1)+a)%modulus],[]⟩) rfl (by simp) ?_
  exact .refl _

theorem flags (i : Input) (id error : Nat) :
    rejectFlag i id error = (error ||| (id ^^^ read 4 i.data)) ||| env i := by
  rw [rejectFlag, Nat.or_assoc, Nat.or_comm (env i)]

end Proof.LibraryABI.Fast
end FormalEVM
