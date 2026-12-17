import FormalEVM.IR.Auto.TokenPeers
import FormalEVM.Token.Creation

/-! Recover a token book for an arbitrary journal from a certified deployment.
    The touched keys may vary between histories. An idle peer has a valid
    account of its state but does not count as exercised coverage. -/
namespace FormalEVM.IR.Auto.TokenPeers
open World World.Execution ServiceReplay
open DSL.Examples.Token (Reachable)

def Origin (x creator : Address) (j : State) : Prop :=
  creator.val ≠ 0 ∧ Calls.precompile x = false ∧ j.ledger.code x = Token.code ∧
    j.ledger.state.current x =
      (Token.Creation.installed creator.val x.val (EVM.Deployment.initial x.val [])).current

def Accounted (x creator : Address) (j : State) (qs : List RecordedCall) (k : State) : Prop :=
  let ks := cells x creator [] qs
  let s := DSL.Examples.Token.deployed creator.val
  Reachable s ∧ Token.Represents (Token.tracked ks) (project j x) s ∧
    Linked (peer x (Token.tracked ks)) s qs k

theorem fromOrigin {x creator : Address} {j k : State} {xs : List Request} {qs : List RecordedCall}
    (origin : Origin x creator j) (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (apart : Token.separated (cells x creator [] qs) = true) :
    Accounted x creator j qs k := by
  obtain ⟨good,_,image,slots⟩ := origin
  have issued := Token.separated_sound apart (k := .balance creator.val) (.head _)
  have valid := DSL.Examples.Token.initial creator.isLt good
  have rep : Token.Represents (Token.tracked (cells x creator [] qs)) (project j x)
      (DSL.Examples.Token.deployed creator.val) := by
    intro c mem
    change j.ledger.state.current x c.slot = _
    rw [slots]
    exact (Token.Creation.cell creator.val x.val (EVM.Deployment.initial x.val [])
      good (fun _ _ => rfl) c).mpr (issued c mem)
  exact ⟨valid,rep,linkedOfCells ⟨image,valid,rep⟩ played
    (fun q mem own => (direct q mem).trans own) apart⟩

end FormalEVM.IR.Auto.TokenPeers
