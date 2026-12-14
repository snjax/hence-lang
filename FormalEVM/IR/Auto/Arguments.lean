import FormalEVM.IR.Auto.Steps

namespace FormalEVM.IR.Auto
open EVM

/-- Width checks use absolute calldata offsets, including the selector.
    Uint256 needs no branch, as CALLDATALOAD always yields a word. -/
def Fits (i : Input) : List (Nat × Nat) → Prop
  | [] => True
  | (pos,bits)::tail => read 32 (i.data.drop pos) < 2^bits ∧ Fits i tail

def screens (c : Bytes) (pc bad : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (pos,bits)::tail =>
    Region.sees c pc [.lit 1 pos,.op 0x35,.lit 1 bits,.op 0x1c,.lit 1 bad,.op 0x57] &&
      screens c (pc+9) bad tail

variable {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State}
  {cap pc bad : Nat} {xs : List Nat} {m : DSL.Method} {keep : Bool}

theorem screen (tests : List (Nat × Nat))
    (p : Reached c i e s cap ⟨pc,xs,[]⟩ s)
    (chk : screens c pc bad tests = true)
    (deny : Region.reject c bad = true) (lim : xs.length ≤ 1022)
    (budget : cap + 25 * tests.length + 5 ≤ 500) :
    (Fits i tests ∧ Reached c i e s (cap + 25 * tests.length) ⟨pc + 9 * tests.length,xs,[]⟩ s) ∨
    (¬ Fits i tests ∧ Finished c i e s 500 true [] s) := by
  induction tests generalizing pc cap with
  | nil => exact .inl ⟨True.intro,by simpa using p⟩
  | cons h rest ih =>
    obtain ⟨pos,bits⟩ := h
    simp only [screens,Region.sees,Bool.and_eq_true,decide_eq_true_eq] at chk
    obtain ⟨⟨⟨a,av⟩,b,⟨d,dv⟩,g,⟨f,fv⟩,j,_⟩,tail⟩ := chk
    let x := read 32 (i.data.drop pos)
    have p1 := tick p 3 (pc+2) (pos::xs) (Proof.Steps.push1 a av) (by simp;omega)
    have p2 := tick p1 3 (pc+3) (x::xs) (by simp only [step,b]; rfl) (by simp;omega)
    have p3 := tick p2 3 (pc+5) (bits::x::xs) (Proof.Steps.push1 d dv) (by simp;omega)
    have p4 := tick p3 3 (pc+6) ((x >>> bits)::xs) (by simp only [step,g]) (by simp;omega)
    have p5 := tick p4 3 (pc+8) (bad::(x >>> bits)::xs) (Proof.Steps.push1 f fv) (by simp;omega)
    have dest := of_decide_eq_true (Bool.and_eq_true_iff.mp deny).2
    have ok : (x >>> bits) = 0 ↔ x < 2^bits := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    simp only [List.length_cons] at budget ⊢
    rcases branch p5 j dest lim with ⟨h,q⟩ | ⟨h,q⟩
    · rcases ih q tail (by omega) with ⟨a,b⟩ | ⟨a,b⟩
      · refine .inl ⟨⟨ok.mp h,a⟩,?_⟩
        rw [show cap + 25 * (rest.length+1) = cap+25 + 25 * rest.length by omega,
          show pc + 9 * (rest.length+1) = pc+9 + 9 * rest.length by omega]
        exact b
      · exact .inr ⟨fun ab => a ab.2,b⟩
    · exact .inr ⟨fun ab => h (ok.mpr ab.1),q.abort deny lim (by omega)⟩

/-- Programs choose a sequence of checks. The equivalence disallows
    forgetting an input even if that argument is absent from the body. -/
structure Screen (c : Bytes) (m : DSL.Method) (pc bad : Nat)
    (tests : List (Nat × Nat)) : Prop where
  complete : ∀ i, m.toSignature.accepts (StaticABI.args m i) = true ↔ Fits i tests
  code : screens c pc bad tests = true
  exit : Region.reject c bad = true
  budget : 235 + 25 * tests.length + 5 ≤ 500

variable {tests : List (Nat × Nat)}

theorem Screen.dirty (a : Screen c m pc bad tests) : RejectsDirty c m pc keep := by
  intro i e s dirty p
  rcases screen tests p a.code a.exit (by split <;> simp) a.budget with ok | no
  · exact absurd ((a.complete i).mpr ok.1) dirty
  · exact no.2

theorem Screen.clean (a : Screen c m pc bad tests)
    (h : StaticABI.Decodes m i) (p : Reached c i e s 235 ⟨pc,xs,[]⟩ s)
    (lim : xs.length ≤ 1022) :
    Fits i tests ∧ Reached c i e s (235 + 25 * tests.length) ⟨pc + 9 * tests.length,xs,[]⟩ s := by
  exact (screen tests p a.code a.exit lim a.budget).resolve_right
    (fun bad => bad.1 ((a.complete i).mp h.2.2))

theorem uintClean (m : DSL.Method) (h : ∀ ty ∈ m.inputs, ty = .uint) :
    RejectsDirty c m pc keep := by
  intro i e s bad
  exact absurd (uintOnly _ h i) bad

end FormalEVM.IR.Auto
