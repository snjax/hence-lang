import TokenState

namespace FormalEVM.Bridge.ERC20
open FormalEVM.EVM
open FormalEVM.Token
open FormalEVM.Bridge.Slots
open FormalEVM.DSL.Examples.Token (deploy_iff deployed deployPlan supply)
open Ethereum (State UInt256)

set_option maxRecDepth 4096

structure Fresh (s : State) : Prop where
  present : Present s
  writable : s.executionEnv.perm = true
  created : s.substate.createdAccounts.contains s.executionEnv.codeOwner = true
  empty : ∀ k : UInt256, storage s k = 0

variable {s : State}

private theorem bootSchedule (fresh : Fresh s) {schedule : Nat → Storage.Outcome}
    (run : ∀ n, Storage.run Token.init (Pure.input s)
      (Creation.env s.executionEnv.source.val s.executionEnv.codeOwner.val) n (project s)
        = schedule n) :
    Executes Slots.Token.Creation.rt (Pure.input s) (env s) (project s) schedule := by
  have same : env s = Creation.env s.executionEnv.source.val s.executionEnv.codeOwner.val := by
    simp [env,Creation.env,Ethereum.State.originalStorage,fresh.writable,fresh.created]
  intro t entry i envEq h fuel bound
  rw [←run,←same,←i,←envEq]
  exact Slots.Token.Creation.equivalent t _ entry h fuel bound

/-- The owner remains present. The ABI event is appended to the actual
    log series and every physically separated key represents the DSL. -/
def Activated (s t : State) : Prop :=
  let who := s.executionEnv.source.val
  Present t ∧
    journal t = journal s ++ [Creation.mint who s.executionEnv.codeOwner.val] ∧
    ∀ c : Cell, Reading t c (deployed who) ↔ c.Separate (.balance who)

/-- Direct constructor execution in a freshly created EVMLean account.
    Deposit and transaction charges are external to this frame. -/
theorem activate (entry : Pure.Entry Slots.Token.Creation.rt s) (fresh : Fresh s) :
    let who := s.executionEnv.source.val
    let need := Creation.cost who (project s)
    if (Pure.input s).value ≠ 0 then Reverts s 20 20 []
    else
      DSL.Examples.Token.initializes who [] (deployPlan who).toOutcome (deployed who) ∧
      if who = 0 then Reverts s 54 54 Creation.invalidReceiver
      else DSL.Examples.Token.Reachable (deployed who) ∧
        Commits s need need Slots.Token.Runtime.rt (Activated s) := by
  let who := s.executionEnv.source.val
  let address := s.executionEnv.codeOwner.val
  let i := Pure.input s
  let st := project s
  dsimp only
  by_cases paid : i.value = 0
  · rw [ite_eq_right (not_not.mpr paid)]
    have spec : DSL.Examples.Token.initializes who [] (deployPlan who).toOutcome (deployed who) :=
      (deploy_iff s.executionEnv.source.isLt).mpr ⟨rfl,rfl⟩
    refine ⟨spec,?_⟩
    by_cases zero : who = 0
    · rw [ite_eq_left zero]
      refine reverts entry fresh.present (bootSchedule fresh ?_)
      change ∀ n, Storage.run Token.init i (Creation.env who address) n st = _
      rw [zero]
      exact Creation.zero i address st paid
    · rw [ite_eq_right zero]
      have empty : Creation.Fresh st := fun _ _ => fresh.empty _
      have check := bootSchedule fresh
        (Creation.accepted i who address st paid zero (empty _ (keccak_lt _)))
      refine ⟨?_,(commits entry fresh.present check).map ?_⟩
      · rw [deployPlan,ite_eq_right zero] at spec
        exact .deploy spec
      · intro t h
        exact ⟨h.existsOwner,h.logs.symm,
          fun c => (reading h c _).trans (Creation.cell who address st zero empty c)⟩
  · rw [ite_eq_left paid]
    exact reverts entry fresh.present
      (bootSchedule fresh (Creation.attached i who address st paid))

end FormalEVM.Bridge.ERC20
