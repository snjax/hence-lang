import Hence.IR.Auto.ServiceSchedule
import Hence.IR.Auto.Batch.JournalWhole
import Hence.Market.RouteInputProgress
import Hence.Market.BookFrames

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

/-- Only a call to another planned contract can reach the interpreter.
    A declined pool forecast remains a decline. -/
def withPeers (who : List Nat) (roots : List Bundle.Item)
    (z : State) (i : Request) : Option (Option Outcome) :=
  if ServiceRoots.inPlan roots i then interaction who i.frame.owner z i
  else if i.payable z then some (run (i.credit z) i.frame) else none

def mixed (who : List Nat) (roots plan : List Bundle.Item) (tokens : List Address)
    (k : State) (xs : List Request) : Option Series.Result :=
  Series.drive (withPeers who roots) (ServiceRoots.inPlan plan)
    (fun q => Book.covers who roots tokens [q]) k xs

def SoundPrefixes (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) : Prop :=
  ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
    ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
      ∀ d ∈ roots, Series.Sound k (interaction who d.target k)

private def Admitted (roots sites : List Bundle.Item)
    (predict : List Nat → State → Series.Predictor) :=
  ∀ who k, (∀ d ∈ roots, Series.Sound k (interaction who d.target k)) →
    Series.Sound k (Series.guard (ServiceRoots.inPlan sites) (predict who k))

private theorem atRoot (inside : ServiceRoots.inPlan roots i = true)
    (here : ∀ d ∈ roots, Series.Sound k (interaction who d.target k))
    (hit : interaction who i.frame.owner k i = some r) :
    driveJournal k [i] = r.map (fun o => ([i.record k o],i.settle k o)) := by
  have own := (Bool.and_eq_true_iff.mp inside).2
  obtain ⟨d,mem,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp own)
  rw [← same] at hit
  exact here d mem i r hit

variable {sites : List Bundle.Item} {predict : List Nat → State → Series.Predictor}

private theorem step (sub : sites ⊆ plan) (admitted : Admitted roots sites predict)
    (h : SoundPrefixes roots plan creator tokens j)
    (ready : Book.ready who creator = true)
    (ran : driveJournal j past = some (prev,k))
    (ok : past.all (ServiceRoots.inPlan plan) = true)
    (seen : Book.covers who roots tokens prev = true) :
    Series.Step (predict who) (ServiceRoots.inPlan sites)
      (fun q => Book.covers who roots tokens [q]) k := by
  intro xs rs z done good pass
  have all : driveJournal j (past ++ xs) = some (prev ++ rs,z) := by
    rw [driveJournal_append,ran]
    simp [done]
  have here := h (past ++ xs)
  rw [inspected all (joinedPlan sub ok good)] at here
  exact admitted who z (here who ready (joinedCoverage seen pass))

/-- The prefix may include setup and token operations on the wider plan.
    A completed forecast gives a joint audit that can serve as the next
    prefix. A predicted unsupported call prevents both journals completing. -/
def SequenceSpec (evaluate : List Nat → State → List Request → Option Series.Result)
    (result : HistoryResult) (roots plan : List Bundle.Item)
    (creator : Address) (tokens : List Address) (j : State) : Prop :=
  ∀ who, Book.ready who creator = true →
    ∀ past prev k, driveJournal j past = some (prev,k) →
      past.all (ServiceRoots.inPlan plan) = true → Book.covers who roots tokens prev = true →
      ∀ xs r, evaluate who k xs = some r →
        driveJournal k xs = r ∧
        driveJournal j (past ++ xs) = r.map (fun (qs,z) => (prev ++ qs,z)) ∧
        ∀ qs z, r = some (qs,z) →
          (past ++ xs).all (ServiceRoots.inPlan plan) = true ∧
          Book.covers who roots tokens (prev ++ qs) = true ∧
          Book.Audited result roots plan creator tokens j who (past ++ xs) (prev ++ qs) z

private theorem sequenceSpec {result : HistoryResult} (sub : sites ⊆ plan)
    (admitted : Admitted roots sites predict)
    (h : SoundPrefixes roots plan creator tokens j)
    (participants : Book.Executed result roots plan creator tokens j) :
    SequenceSpec (fun who => Series.drive (predict who) (ServiceRoots.inPlan sites)
      (fun q => Book.covers who roots tokens [q])) result roots plan creator tokens j := by
  intro who ready past prev k ran ok seen xs r hit
  have valid := Series.sound (step sub admitted h ready ran ok seen) hit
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
  exact ⟨planned,covered,participants who ready _ _ _ all planned covered⟩

def Sequences (result : HistoryResult) (roots plan : List Bundle.Item)
    (creator : Address) (tokens : List Address) (j : State) : Prop :=
  SequenceSpec (fun who => series who roots tokens) result roots plan creator tokens j

theorem sequences {result : HistoryResult} (sub : roots ⊆ plan)
    (h : SoundPrefixes roots plan creator tokens j)
    (participants : Book.Executed result roots plan creator tokens j) :
    Sequences result roots plan creator tokens j := by
  refine sequenceSpec (predict := fun who z i => interaction who i.frame.owner z i)
    sub ?_ h participants
  intro who k here i r hit
  unfold Series.guard at hit
  split at hit
  · exact atRoot (by assumption) here hit
  · contradiction

def Mixed (result : HistoryResult) (roots plan : List Bundle.Item)
    (creator : Address) (tokens : List Address) (j : State) : Prop :=
  SequenceSpec (fun who => mixed who roots plan tokens) result roots plan creator tokens j

theorem mixedSequences {result : HistoryResult}
    (h : SoundPrefixes roots plan creator tokens j)
    (participants : Book.Executed result roots plan creator tokens j) :
    Mixed result roots plan creator tokens j := by
  refine sequenceSpec (predict := fun who => withPeers who roots)
    (sites := plan) (fun _ mem => mem) ?_ h participants
  intro who k here i r hit
  simp only [Series.guard,withPeers] at hit
  split at hit
  · split at hit
    · exact atRoot (by assumption) here hit
    · split at hit
      next paid =>
        cases Option.some.inj hit
        simp only [driveJournal,paid,not_true_eq_false,↓reduceIte]
        cases run (i.credit k) i.frame <;> rfl
      next => contradiction
  · contradiction

/-- Infer a candidate for a routed token order from the current pool
    bindings. Prefer the requested token, but keep a second binding even
    on self or unknown inputs so the registry can certify refusals. The
    immutable runtime fixes the order of the two entries. A storage getter
    instead validates the requested cell. Every candidate is rechecked by
    the admission rule. An invalid table disables registry-dependent paths. -/
def registryHint (roots : List Bundle.Item) (k : State) (f : Frame) : Registry.Config := Id.run do
  let unused : Registry.Config := ⟨0,0,0,0⟩
  let some (.routed kind) := routeRow f | return unused
  if kind.market == .exchange then return unused
  let peers := (roots.map (·.target)).filter (· != f.owner)
  let first :: rest := peers | return unused
  let token := Direct.Meter.token k
  let arg := (kind.order (Pure.input f)).address
  let b := if rest.isEmpty then first else (peers.find? (fun p => (token p).val == arg)).getD first
  let factory := Route.Costed.address ((project k f.owner).current Exchange.factorySlot)
  let c : Registry.Config := ⟨token b,token f.owner,b,f.owner⟩
  return if k.ledger.code factory == c.runtime then c else ⟨c.tokenB,c.tokenA,f.owner,b⟩

/-- Admit only direct planned requests. Planned peers, including other
    contracts that call into a pool, use ordinary EVM coverage. -/
def checkStep (who : List Nat) (roots plan : List Bundle.Item) (k : State) (i : Request) : Bool :=
  ServiceRoots.inPlan plan i &&
    if ServiceRoots.inPlan roots i then
      checkNextWith (registryHint roots k i.frame) roots who i.frame.owner k i
    else decide (i.payable k) && Coverage.Suffix.checks 1024 (i.credit k) i.frame

/-- Check the initial book and forecast only the proper prefixes needed
    to decide each successive request. The step checks can execute frames. -/
def checkSchedule (who : List Nat) (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) (xs : List Request) : Bool :=
  Book.ready who creator && Series.checks (withPeers who roots) (checkStep who roots plan)
    (fun q => Book.covers who roots tokens [q]) j xs

/-- Inspect the final footprint as well, without asking for a receipt.
    Completed sibling calls can require execution. -/
def checkCovered (who : List Nat) (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) (xs : List Request) : Bool :=
  Book.ready who creator && Series.checksWith (withPeers who roots) (checkStep who roots plan)
    (fun q => Book.covers who roots tokens [q]) (Book.checkFrames who roots tokens 1024) j xs

def Schedule (roots plan : List Bundle.Item) (creator : Address) (tokens : List Address)
    (j : State) : Prop :=
  ∀ who xs, checkSchedule who roots plan creator tokens j xs = true →
    Series.Scheduled (withPeers who roots) (checkStep who roots plan) j xs ∧
    ∃ qs k, driveJournal j xs = some (qs,k)

def Covered (result : HistoryResult) (roots plan : List Bundle.Item) (creator : Address)
    (tokens : List Address) (j : State) : Prop :=
  ∀ who xs, checkCovered who roots plan creator tokens j xs = true →
    Series.Scheduled (withPeers who roots) (checkStep who roots plan) j xs ∧
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      Book.Audited result roots plan creator tokens j who xs qs k

theorem Schedule.covered {result : HistoryResult}
    (h : Schedule roots plan creator tokens j)
    (audit : Book.Executed result roots plan creator tokens j) :
    Covered result roots plan creator tokens j := by
  intro who xs yes
  obtain ⟨ready,ok⟩ := Bool.and_eq_true_iff.mp yes
  have steps := (h who xs (Bool.and_eq_true_iff.mpr ⟨ready,Series.checksWith.basic ok⟩)).1
  obtain ⟨qs,k,ran,inside,seen⟩ := steps.records (accept := ServiceRoots.inPlan plan) ok
    (fun _ _ admit => (Bool.and_eq_true_iff.mp admit).1)
    (fun _ _ _ last done => Book.checkFrames.covers last done)
  refine ⟨steps,qs,k,ran,audit who ready _ _ _ ran inside ?_⟩
  simpa using joinedCoverage (prev:=[]) (who:=who) (roots:=roots) (tokens:=tokens)
    (by simp [Book.covers,ServiceRoots.Checks.footprint,AddressBook.covers,TokenPeers.calls]) seen

theorem schedule
    (h : ∀ xs, let (qs,k) := ServiceRoots.inspect plan j xs
      ∀ who, Book.ready who creator = true → Book.covers who roots tokens qs = true →
        ∀ d ∈ roots, DefiniteWith roots who d.target k) : Schedule roots plan creator tokens j := by
  intro who xs yes
  obtain ⟨ready,pass⟩ := Bool.and_eq_true_iff.mp yes
  suffices step : Series.Progress (withPeers who roots) (checkStep who roots plan)
      (ServiceRoots.inPlan plan) (fun q => Book.covers who roots tokens [q]) j from
    ⟨step.schedule pass,(step.schedule pass).ran⟩
  intro past prev k played inside seen i ok
  obtain ⟨active,admit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨active,?_⟩
  unfold withPeers
  split at admit
  next root =>
    simp only [root,↓reduceIte]
    have proved := h past
    rw [inspected played inside] at proved
    have whole : Book.covers who roots tokens prev = true := by
      simpa using joinedCoverage (prev:=[]) (who:=who) (roots:=roots) (tokens:=tokens)
        (by simp [Book.covers,ServiceRoots.Checks.footprint,AddressBook.covers,TokenPeers.calls]) seen
    obtain ⟨d,mem,same⟩ := List.mem_map.mp
      (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp root).2)
    have atSite := proved who ready whole d mem
    rw [same] at atSite
    exact atSite _ i admit
  next other =>
    obtain ⟨fee,covered⟩ := Bool.and_eq_true_iff.mp admit
    have paid := of_decide_eq_true fee
    obtain ⟨o,ran⟩ := Coverage.Suffix.total covered
    exact ⟨o,by simp [other,paid,ran],by simp [driveJournal,paid,ran]⟩

end Hence.Market.Replay.Next
