import FormalEVM.Stable.System
import FormalEVM.Token.Visit

namespace FormalEVM.Stable
open World World.Execution
set_option maxRecDepth 12000

def replaceToken (z : System) (a : Nat) (s : DSL.State) : System :=
  {z with tokens := fun b => if b = a then s else z.tokens b}

variable {k : Scopes} {z : System} {j : State} {f : Frame} {a : Nat}

theorem Linked.opening (h : Linked k j z) (o : Opening) : Linked k (o.enter j) z :=
  ⟨h.installed,h.token,h.pool.stable rfl,fun b hb key tracked => h.funds b hb key tracked,h.valid⟩

theorem Linked.direct {t : DSL.State} {out : Outcome} (h : Linked k j z)
    (li : listed a) (v : Token.External.Visit 257 (addr a) (k a) f)
    (change : Token.External.Direct 257 (k a) (z.tokens a) t j f out) :
    Linked k out.pending (replaceToken z a t) := by
  have other : (257 : Address) ≠ f.owner := by rw [v.owner]; exact Ne.symm (listed_other li)
  refine ⟨by rw [change.code]; exact h.installed,by rw [change.code]; exact h.token,
    h.pool.stable (change.unaffected other),?_,h.valid.valid,?_,h.valid.supply⟩
  · intro b hb
    unfold replaceToken
    dsimp only
    split
    · next same =>
      subst b
      rw [←v.owner]
      exact change.rep
    · next diff =>
      have ne : addr b ≠ f.owner := by
        rw [v.owner]
        intro eq
        exact diff ((listed_val hb).symm.trans ((congrArg Fin.val eq).trans (listed_val li)))
      exact change.keeps ne (h.funds b hb)
  · intro b hb
    unfold replaceToken
    dsimp only
    split
    · next same =>
      subst b
      exact ⟨change.asset,Nat.le_trans (h.valid.covered a li).cash
        (Nat.mul_le_mul_right _ change.covered)⟩
    · exact h.valid.covered b hb

theorem Linked.visit (h : Linked k j z) (li : listed a)
    (v : Token.External.Visit 257 (addr a) (k a) f) :
    ∃ out t, run j f = some out ∧
      Token.External.Direct 257 (k a) (z.tokens a) t j f out ∧
      Linked k out.pending (replaceToken z a t) := by
  have native : Calls.precompile (addr a) = false := by
    rcases li with rfl | rfl | rfl <;> decide
  obtain ⟨out,t,run,change⟩ := v.profile native (h.token a li) (h.valid.covered a li).asset (h.funds a li)
  exact ⟨out,t,run,change,h.direct li v change⟩

end FormalEVM.Stable
