import FormalEVM.IR.Checked.Program

namespace FormalEVM.IR.Checked
open EVM IR.Region

/-- At a fault PC the caller can share a single four-byte revert site.
    A successful return consumes the dynamic destination as well as all
    internal temporaries. No restriction is placed on the caller's memory. -/
def Returned (c : Bytes) (i : Input) (m : Bytes) (tail : List Nat) (reject ret pc : Nat)
    (xs : List Nat) (paid : Nat) : Option Nat → Prop
  | some y => y < modulus ∧ Path c i ⟨pc,xs++ret::tail,m⟩ paid ⟨ret,y::tail,m⟩
  | none => ∃ ys : List Nat, ys.length ≤ 1022 ∧ Path c i ⟨pc,xs++ret::tail,m⟩ paid ⟨reject,ys,m⟩

variable {c : Bytes} {i : Input} {m : Bytes} {tail xs ys : List Nat}
  {reject ret pc dest paid cost : Nat} {result : Option Nat}

theorem Returned.before (h : Returned c i m tail reject ret dest ys cost result)
    (p : Path c i ⟨pc,xs++ret::tail,m⟩ paid ⟨dest,ys++ret::tail,m⟩) :
    Returned c i m tail reject ret pc xs (paid+cost) result := by
  cases result with
  | none =>
    obtain ⟨zs,l,h⟩ := h
    exact ⟨zs,l,p.trans h⟩
  | some y => exact ⟨h.1,p.trans h.2⟩

theorem Runs.after {α : Type} {out : Option α} {stack : α → List Nat}
    {gas : α → Nat} {next : α → Option Nat}
    (p : Runs c i m (ret::tail) reject pc xs dest paid (do let a ← out; return stack a))
    (q : ∀ a, out = some a → Words (stack a) →
      Returned c i m tail reject ret dest (stack a) (gas a) (next a)) :
    Returned c i m tail reject ret pc xs (paid+(out.map gas).getD 0) (out >>= next) := by
  cases out with
  | none => exact p
  | some a => exact (q a rfl p.1).before p.2

theorem destination (op : (c[pc]?.getD 0).toNat = 0x5b) (room : xs.length ≤ 1024) :
    Path c i ⟨pc,xs,m⟩ 1 ⟨pc+1,xs,m⟩ := by
  refine Path.first (g:=1) ?_ (by simp; assumption) (.refl _)
  simp only [step,op]

end FormalEVM.IR.Checked
