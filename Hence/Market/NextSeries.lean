import Hence.IR.Auto.ServiceForecast
import Hence.IR.Auto.Batch.JournalWhole
import Hence.Market.NextInteraction

/-! Forecast a sequence of interacting Market calls after a checked prefix.
    Only the proof uses prefix inspection. The executable driver starts
    at the prefix ledger and checks the new calls as they are generated. -/
namespace Hence.Market.Replay.Next
open IR.Auto IR.Auto.ServiceReplay Proof World World.Execution
attribute [local irreducible] run driveJournal interaction
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {roots plan : List Bundle.Item} {tokens : List Address} {creator : Address}
  {j k : State} {who : List Nat} {past xs : List Request} {prev qs : List RecordedCall}

/-- The footprint includes reverted and discarded observations. Per-record
    checks on the suffix suffice for coverage of the entire history. -/
private theorem joinedCoverage (first : Book.covers who roots tokens prev = true)
    (next : qs.all (fun q => Book.covers who roots tokens [q]) = true) :
    Book.covers who roots tokens (prev ++ qs) = true := by
  simp only [Book.covers,ServiceRoots.Checks.footprint,AddressBook.covers,TokenPeers.calls,
    List.all_flatMap,List.all_append,List.all_eq_true,Bool.and_eq_true] at first next ⊢
  exact ⟨fun d mem => ⟨first.1 d mem,fun q m => (next q m).1 d mem q (.head _)⟩,
    fun x mem => ⟨first.2 x mem,fun q m => (next q m).2 x mem q (.head _)⟩⟩

private theorem joinedPlan (sub : roots ⊆ plan)
    (old : past.all (ServiceRoots.inPlan plan) = true)
    (new : xs.all (ServiceRoots.inPlan roots) = true) :
    (past ++ xs).all (ServiceRoots.inPlan plan) = true := by
  rw [List.all_append,old,Bool.true_and]
  simp only [List.all_eq_true,ServiceRoots.inPlan,Bool.and_eq_true,List.contains_iff_mem] at new ⊢
  exact fun i m => ⟨(new i m).1,List.map_subset _ sub (new i m).2⟩

private theorem inspected (ran : driveJournal j xs = some (qs,k))
    (ok : xs.all (ServiceRoots.inPlan plan) = true) :
    ServiceRoots.inspect plan j xs = (qs,k) := by
  have full : xs.takeWhile (ServiceRoots.inPlan plan) = xs := by
    simpa only [List.append_nil,List.takeWhile_nil] using
      (List.takeWhile_append_of_pos (l₂:=[]) (List.all_eq_true.mp ok))
  rw [ServiceRoots.inspect,full,Batch.JournalReplay.inspect.ofRun ran]

/-- Resolve each parent by the active pool address. Restrict parent calls
    to delivered roots, even if another address is in the deployment plan. -/
def series (who : List Nat) (roots : List Bundle.Item) (tokens : List Address)
    (k : State) (xs : List Request) : Option Series.Result :=
  Series.drive (fun z i => interaction who i.frame.owner z i) (ServiceRoots.inPlan roots)
    (fun q => Book.covers who roots tokens [q]) k xs

def SoundPrefixes (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) : Prop :=
  ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
    ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
      ∀ d ∈ roots, Series.Sound k (interaction who d.target k)

private theorem step (sub : roots ⊆ plan) (h : SoundPrefixes roots plan creator tokens j)
    (ready : Book.ready who creator = true)
    (ran : driveJournal j past = some (prev,k))
    (ok : past.all (ServiceRoots.inPlan plan) = true)
    (seen : Book.covers who roots tokens prev = true) :
    Series.Step (fun z i => interaction who i.frame.owner z i) (ServiceRoots.inPlan roots)
      (fun q => Book.covers who roots tokens [q]) k := by
  intro xs rs z done good pass i r hit
  have all : driveJournal j (past ++ xs) = some (prev ++ rs,z) := by
    rw [driveJournal_append,ran]
    simp [done]
  have here := h (past ++ xs)
  rw [inspected all (joinedPlan sub ok good)] at here
  unfold Series.guard at hit
  split at hit
  next inside =>
    have own := (Bool.and_eq_true_iff.mp inside).2
    obtain ⟨d,mem,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp own)
    dsimp only at hit here
    rw [← same] at hit
    exact here who ready (joinedCoverage seen pass) d mem i r hit
  next => contradiction

/-- The prefix may include setup and token operations on the wider plan.
    A completed forecast gives a joint audit that can serve as the next
    prefix. A predicted unsupported call prevents both journals completing. -/
def Sequences (result : HistoryResult) (roots plan : List Bundle.Item)
    (creator : Address) (tokens : List Address) (j : State) : Prop :=
  ∀ who, Book.ready who creator = true →
    ∀ past prev k, driveJournal j past = some (prev,k) →
      past.all (ServiceRoots.inPlan plan) = true → Book.covers who roots tokens prev = true →
      ∀ xs r, series who roots tokens k xs = some r →
        driveJournal k xs = r ∧
        driveJournal j (past ++ xs) = r.map (fun (qs,z) => (prev ++ qs,z)) ∧
        ∀ qs z, r = some (qs,z) →
          (past ++ xs).all (ServiceRoots.inPlan plan) = true ∧
          Book.covers who roots tokens (prev ++ qs) = true ∧
          Book.Audited result roots plan creator tokens j who (past ++ xs) (prev ++ qs) z

theorem sequences {result : HistoryResult} (sub : roots ⊆ plan)
    (h : SoundPrefixes roots plan creator tokens j)
    (participants : Book.Participants result roots plan creator tokens j) :
    Sequences result roots plan creator tokens j := by
  intro who ready past prev k ran ok seen xs r hit
  have valid := Series.sound (step sub h ready ran ok seen) hit
  have all : driveJournal j (past ++ xs) = r.map (fun (qs,z) => (prev ++ qs,z)) := by
    rw [driveJournal_append,ran]
    simp only [bind,Option.bind,valid.1]
    cases r <;> rfl
  refine ⟨valid.1,all,?_⟩
  rintro qs z eq
  obtain ⟨inPlan,checked⟩ := valid.2 qs z eq
  have planned := joinedPlan sub ok inPlan
  have covered := joinedCoverage seen checked
  rw [eq] at all
  exact ⟨planned,covered,(participants who ready).2.2 _ _ _ all planned covered⟩

end Hence.Market.Replay.Next
