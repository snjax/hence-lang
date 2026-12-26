import Hence.Theory
open Hence.Core Spec
hence_import EtherOwn from "../EtherOwn.hence"
theorem both (h : Life EtherOwn.spec) (G : Group) (alone : h.others G = []) : h.now.given = 0 ∧ h.gain G ether ≤ 0 := by
  refine h.by_within G ether (J := fun (s : EtherOwn.State) g => s.given = 0 ∧ g ≤ 0) (fun s g => s.given = 0 ∧ g ≤ 0) (fun c => c.sender ∈ h.outside G) (Life.only_members alone) ?_ ?_ ?_
  · intro s _ _ made
    cases made with | create made =>
    open_step made of EtherOwn
    simp_all [paidIn]
  all_goals
    intro a c m xs b g _ _ _ self who _ s e
    have no : c.sender ≠ c.self := by rw [self]; intro e; exact h.not_member G (e ▸ who)
    each_step s
    all_goals simp_all [Through]
    all_goals simp [paidIn,Request.gain,ether]
    all_goals split <;> omega
theorem ether_safe (h : Life EtherOwn.spec) (G : Group) (alone : h.others G = []) : h.gain G ether ≤ 0 := (both h G alone).2
theorem never_given (h : Life EtherOwn.spec) (G : Group) (alone : h.others G = []) : h.now.given = 0 := (both h G alone).1
theorem same_as_others (h : Life EtherOwn.spec) (G : Group) (quiet : ∀ c ∈ h.entries, c.ctx.sender ∈ h.outside G) : h.others G = [] := by
  simp only [Life.others,List.filter_eq_nil_iff]
  intro c m
  simpa using quiet c m
/-- Anybody calls `take`, and then `given` is 1. The premise leaves out the call of the contract to itself. -/
theorem by_outside (h : Life EtherOwn.spec) (G : Group) (quiet : ∀ c ∈ h.entries, c.ctx.sender ∈ h.outside G) : h.now.given = 0 :=
  (both h G (same_as_others h G quiet)).1
