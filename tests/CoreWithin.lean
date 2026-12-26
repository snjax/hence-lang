import Hence.Theory

/-! Amounts in a contract that lets others in while it waits, by `Life.gain_within`. -/
open Hence.Core Hence.Core.Spec

hence_import Lender from "../examples/core/Lender.hence"

/-- While a loan is out, others can only repay it and ask what it is. -/
theorem open_methods : doors Lender.spec = ["repay","owed"] := by native_decide

/-- A group that acts alone never gets more ether from the lender than it has paid, less what is left there. Between the calls
nothing is lent. While the client has the money, the group can be ahead by the loan, and no other method is open then. -/
theorem no_free_loan : ∀ h : Life Lender.spec, ∀ G : Group, h.others G = [] → h.gain G ether + h.now.assets ≤ 0 := by
  intro h G alone
  have := h.gain_within G ether (J := fun (a : Lender.State) g => a.lent = 0 ∧ g + a.assets ≤ 0)
    (fun (a : Lender.State) g => g + a.assets ≤ a.lent) (fun c => c.sender ∈ h.outside G)
    (by simpa [Life.others,List.filter_eq_nil_iff] using alone) ?_ ?_ ?_
  · exact this.2
  · rintro c b - - - made
    cases made with | _ made => simp [Lender.create] at made; simp_all
  · rw [open_methods]
    generalize h.outside G = O at *
    intro a c m xs b g va vb real self who kind s j
    each_step s
    all_goals first
      | (simp at kind; done)
      | (simp [Through,paidIn,ether] at *; first | omega | (simp_all; done) | (simp_all; omega))
  · generalize h.outside G = O at *
    intro a c m xs b g va vb real self who kind s j
    each_step s
    all_goals
      simp [Through,paidIn,Request.gain,ether] at *
      first | omega | (simp_all; done) | (simp_all; omega) | (simp_all; split <;> omega)

open Lean in
#eval show CoreM Unit from do
  for a in ← collectAxioms ``no_free_loan do
    unless [``propext,``Classical.choice,``Quot.sound].contains a || (a.toString.splitOn "native_decide").length > 1 do throwError "{a}"
