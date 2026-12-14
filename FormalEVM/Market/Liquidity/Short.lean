import FormalEVM.Market.Liquidity.Entry

/-! ABI length failures do not depend on the slot interpretation. -/
namespace FormalEVM.Market.Liquidity
open World World.Execution

variable {p : Process} {sig : Nat}

theorem addShort (img : image p = code) (cpu : p.cpu = ⟨1501,[sig],[]⟩)
    (short : p.env.data.length < 100) (j : State) :
    eval j p = Gate.rejected j p 46 := by
  have h := depositEntry img cpu
  have bad : ¬ 100 ≤ (input p).data.length := Nat.not_le.mpr short
  have eq : deposit p = ⟨41,⟨63,[],[]⟩,localState p⟩ := by
    unfold deposit addCheck; rw [ite_eq_right (fun a => bad a.2)];rfl
  unfold Prefix at h; rw [eq] at h
  exact rejected (t:=⟨41,⟨63,[],[]⟩,localState p⟩) img h rfl (by simp) j

theorem removeShort (img : image p = code) (cpu : p.cpu = ⟨1774,[sig],[]⟩)
    (short : p.env.data.length < 132 ∨ p.env.value ≠ 0) (j : State) :
    eval j p = Gate.rejected j p 34 := by
  have h := withdrawEntry img cpu
  have bad : ¬ (132 ≤ (input p).data.length ∧ (input p).value = 0) := by
    rintro ⟨a,b⟩
    exact short.elim (fun h => Nat.not_lt.mpr a h) (fun h => h b)
  unfold Prefix withdraw at h; rw [ite_eq_right bad] at h
  exact rejected (t:=⟨29,⟨63,[],[]⟩,localState p⟩) img h rfl (by simp) j

end FormalEVM.Market.Liquidity
