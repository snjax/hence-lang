import Hence.IR.Auto.TokenPeers
import Hence.Token.Creation

/-! Recover a token book for an arbitrary journal from a certified deployment.
    The touched keys may vary between histories. An idle peer has a valid
    account of its state but does not count as exercised coverage. -/
namespace Hence.IR.Auto.TokenPeers
open World World.Execution ServiceReplay
open DSL.Examples.Token (Reachable)

def Origin (x creator : Address) (j : State) : Prop :=
  creator.val ≠ 0 ∧ Calls.precompile x = false ∧ j.ledger.code x = Token.code ∧
    j.ledger.state.current x =
      (Token.Creation.installed creator.val x.val (EVM.Deployment.initial x.val [])).current

def AccountedOn (ks : List Token.Cell) (x creator : Address) (j : State) (qs : List RecordedCall) (k : State) : Prop :=
  let s := DSL.Examples.Token.deployed creator.val
  Reachable s ∧ Token.Represents (Token.tracked ks) (project j x) s ∧
    Linked (peer x (Token.tracked ks)) s qs k

theorem fromOriginOn {ks : List Token.Cell} {x creator : Address} {j k : State} {xs : List Request} {qs : List RecordedCall}
    (origin : Origin x creator j) (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (apart : Token.separated ks = true)
    (present : Token.Cell.balance creator.val ∈ ks)
    (within : ∀ b ∈ calls x qs, ∀ cell ∈ b.message.touched, cell ∈ ks) :
    AccountedOn ks x creator j qs k := by
  obtain ⟨good,_,image,slots⟩ := origin
  have issued := Token.separated_sound apart present
  have valid := DSL.Examples.Token.initial creator.isLt good
  have rep : Token.Represents (Token.tracked ks) (project j x)
      (DSL.Examples.Token.deployed creator.val) := by
    intro c mem
    change j.ledger.state.current x c.slot = _
    rw [slots]
    exact (Token.Creation.cell creator.val x.val (EVM.Deployment.initial x.val [])
      good (fun _ _ => rfl) c).mpr (issued c mem)
  exact ⟨valid,rep,linkedOn ⟨image,valid,rep⟩ played
    (fun q mem own => (direct q mem).trans own) apart within⟩

def Accounted (x creator : Address) (j : State) (qs : List RecordedCall) (k : State) : Prop :=
  AccountedOn (cells x creator [] qs) x creator j qs k

theorem fromOrigin {x creator : Address} {j k : State} {xs : List Request} {qs : List RecordedCall}
    (origin : Origin x creator j) (played : driveJournal j xs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.codeAt = q.frame.owner)
    (apart : Token.separated (cells x creator [] qs) = true) :
    Accounted x creator j qs k :=
  fromOriginOn origin played direct apart (.head _) (fun b hb _ hk =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,hb,hk⟩))

end Hence.IR.Auto.TokenPeers
