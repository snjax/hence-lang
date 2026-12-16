import FormalEVM.IR.Auto.ServiceJournalPolicy
import FormalEVM.World.CodeProbe

/-! Check a finite history before instantiating its certificate. Every
    intermediate receipt is computed once. At the last frame an input rule
    or a machine prefix suffices. No outcome or state is supplied by a user. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run drive project
set_option maxHeartbeats 500000

abbrev FrameTest := State → Frame → Bool

def preflight (owner : Address) (fuel : Nat) (admit cheap : FrameTest)
    (j : State) : List Request → Bool
  | [] => true
  | i :: rest =>
    let f := i.frame
    let k := i.credit j
    if i.payable j ∧ f.owner = owner ∧ f.codeAt = owner ∧ Calls.precompile f.codeAt = false ∧
        admit k f = true then
      if rest.isEmpty then cheap k f || Coverage.Probe.checks fuel k f
      else
        match drive k fuel (start k f) with
        | none => false
        | some o => preflight owner fuel admit cheap (i.settle j o) rest
    else false

theorem preflight.sound {owner : Address} {fuel : Nat} {admit cheap : FrameTest}
    {j : State} {inputs : List Request} {allowed check : Domain}
    (domain : ∀ {k f}, admit k f = true → allowed k f)
    (sufficient : ∀ {k f}, (cheap k f || Coverage.Probe.checks fuel k f) = true → check k f)
    (pass : preflight owner fuel admit cheap j inputs = true) :
    Eligible owner allowed check j inputs := by
  induction inputs generalizing j with
  | nil => trivial
  | cons i rest ih =>
    rw [preflight] at pass
    split at pass
    next ok =>
      obtain ⟨funds,own,addr,native,allow⟩ := ok
      refine ⟨funds,own,addr,domain allow,?_⟩
      split at pass
      next empty =>
          cases rest with
          | nil => exact ⟨sufficient pass,fun _ _ => trivial⟩
          | cons => contradiction
      · split at pass
        · contradiction
        next o done =>
          refine ⟨sufficient (Bool.or_eq_true_iff.mpr (.inr (Coverage.Probe.of_drive native done))),?_⟩
          intro a ran
          have eq := Option.some.inj (ran.symm.trans (Coverage.Probe.completed native done))
          subst a
          exact ih pass
    · contradiction
end FormalEVM.IR.Auto.ServiceReplay
