import Hence.Market.Book
import Hence.IR.Auto.Batch.JournalReplay

/-! Infer a candidate address set from the actual call tree. Book.check independently
    validates it, including keys used only in reverted or discarded frames. -/
namespace Hence.Market.Replay.Book
open World World.Execution Proof IR.Auto IR.Auto.ServiceReplay IR.Auto.Batch

def discover (creator : Address) (j : State) (input : Option (List Request)) : List Nat :=
  match input.bind (driveJournal j) with
  | none => []
  | some (qs,_) =>
    (0 :: creator.val :: (JournalReplay.visits qs).flatMap fun f =>
      f.sender.val :: f.owner.val :: AddressBook.participants f).eraseDups

/-- The reported samples, both pool projections and the token accounting
    all refer to the same execution from the installed state. -/
def Selected (result : HistoryResult) (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) (input : Option (List Request)) : Prop :=
  let who := discover creator j input
  ready who creator = true ∧
  ∃ xs samples k, input = some xs ∧ JournalReplay.play j xs = some (samples,k) ∧
    let qs := samples.map JournalReplay.Sample.record
    driveJournal j xs = some (qs,k) ∧
    (rules result who).Projected roots plan j xs qs k ∧
    ∀ x ∈ tokens, TokenPeers.AccountedOn (AddressBook.cells who) x creator j qs k

theorem Certified.selected {result roots plan creator tokens j input}
    (h : Certified result roots plan creator tokens j (discover creator j input) input) :
    Selected result roots plan creator tokens j input := by
  obtain ⟨ok,pass,accepted⟩ := h
  cases input with
  | none => contradiction
  | some xs =>
    obtain ⟨qs,k,run,projected,tokensOk⟩ := accepted xs pass
    have eq := JournalReplay.play_erase j xs
    rw [run] at eq
    cases replay : JournalReplay.play j xs with
    | none => simp [replay] at eq
    | some pair =>
      obtain ⟨samples,last⟩ := pair
      simp [replay] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨ok,xs,samples,last,rfl,replay,run,projected,tokensOk⟩

end Hence.Market.Replay.Book
