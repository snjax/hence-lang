import Hence.IR.Auto.UniqueCells
import Hence.Market.StateHistory

/-! Extract the finite LP approval footprint of a history. The keys are
    checked on this footprint, without assuming injectivity of Keccak. -/
namespace Hence.Market.Replay
open World World.Execution IR

-- Use the proved selector table instead of hashing a signature per frame.
private def decoded (m : Exchange.Method) (i : EVM.Input) : Bool :=
  let d := Exchange.method m
  decide (Region.sig i = (Exchange.entry m).tag ∧ Region.allowed (StaticABI.size d) i ∧
    d.toSignature.accepts (StaticABI.args d i) = true)

private theorem decoded_iff (m i) : decoded m i = true ↔ Exchange.Decodes m i := by
  simp only [decoded,decide_eq_true_eq,Exchange.Decodes,StaticABI.Decodes,Exchange.selectors]

local instance (m : Exchange.Method) : Decidable (Exchange.localCall m) := by
  unfold Exchange.localCall
  infer_instance

/-- Check a proposed method against the actual local ABI and calldata. -/
def localMethod (m : Exchange.Method) (f : Frame) : Bool :=
  decide (Exchange.localCall m) && decoded m (Pure.input f)

theorem localMethod.sound {m f} (h : localMethod m f = true) :
    Exchange.localCall m ∧ Exchange.Decodes m (Pure.input f) :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
   (decoded_iff _ _).mp (Bool.and_eq_true_iff.mp h).2⟩

def localInput (f : Frame) : Bool := Exchange.rows.any fun m => localMethod m f

theorem localInput.sound {f} (h : localInput f = true) :
    ∃ m, Exchange.localCall m ∧ Exchange.Decodes m (Pure.input f) := by
  obtain ⟨m,_,ok⟩ := List.any_eq_true.mp h
  exact ⟨m,localMethod.sound ok⟩

private def pairs (f : Frame) : List (Nat × Nat) :=
  let i := Pure.input f
  let a := Token.arg i 4
  (if decoded .approve i then [(f.sender.val,a)] else []) ++
  (if decoded .allowance i then [(a,Token.arg i 36)] else []) ++
  (if decoded .transferFrom i then [(a,f.sender.val)] else [])

/-- Only the pairs required by decodable LP calls in this history. -/
def scopeOf (frames : List Frame) : LP.Scope :=
  fun a b => (a,b) ∈ frames.flatMap pairs

instance (frames : List Frame) (a b : Nat) : Decidable (scopeOf frames a b) :=
  inferInstanceAs (Decidable ((a,b) ∈ frames.flatMap pairs))

/-- Deduplicate pairs before computing storage keys. Equal keys for two
    different pairs invalidate the entire scope. -/
def uniqueKeys (ps : List (Nat × Nat)) : Bool :=
  Auto.SlotIndex.check (fun p => LP.limit p.1 p.2) id (Auto.SlotIndex.unique ps)

def keysOk (frames : List Frame) : Bool := uniqueKeys (frames.flatMap pairs)

theorem uniqueKeys.sound {ps} (h : uniqueKeys ps = true) :
    LP.Separate (fun a b => (a,b) ∈ ps) := by
  intro a b c d left right eq
  exact Prod.mk.inj (Auto.SlotIndex.sound h (a := (a,b)) (b := (c,d))
    (Auto.SlotIndex.mem_unique.mpr left) (Auto.SlotIndex.mem_unique.mpr right) eq)

theorem keysOk.sound {frames} (h : keysOk frames = true) : LP.Separate (scopeOf frames) :=
  uniqueKeys.sound h

private theorem covered {live : LP.Scope} {f : Frame}
    (h : ∀ p ∈ pairs f, live p.1 p.2) (j : State) (m : Exchange.Method)
    (dec : Exchange.Decodes m (Pure.input f)) :
    Exchange.Uses live (context j f) (Pure.input f) m := by
  have hit := (decoded_iff _ _).mpr dec
  cases m <;> try exact True.intro
  all_goals
    apply h (_,_)
    simp only [pairs,hit,ite_true,List.mem_append,List.mem_singleton,context]
    first | exact .inl (.inl rfl) | exact .inl (.inr rfl) | exact .inr rfl

def Conflict (fs : List Frame) : Prop :=
  ∃ p : Nat × Nat, scopeOf fs p.1 p.2 ∧ ∃ q : Nat × Nat, scopeOf fs q.1 q.2 ∧
    LP.limit p.1 p.2 = LP.limit q.1 q.2 ∧ p ≠ q

theorem keysOk.conflict {fs} (bad : keysOk fs ≠ true) : Conflict fs := by
  obtain ⟨p,left,q,right,fail⟩ := Auto.SlotIndex.conflict (Bool.eq_false_iff.mpr bad)
  exact ⟨p,Auto.SlotIndex.mem_unique.mp left,q,Auto.SlotIndex.mem_unique.mp right,fail⟩

/-- Use the actual entry balance including the payment. The owner and
    timestamp are already bounded by their machine types. -/
def ambientOK (j : State) (f : Frame) : Bool :=
  let a := Exchange.ambient j f
  decide (a.balance < EVM.modulus ∧ a.value ≤ a.balance)

theorem ambientOK.sound {j f} (h : ambientOK j f = true) : (Exchange.ambient j f).Valid := by
  obtain ⟨small,paid⟩ := of_decide_eq_true h
  exact ⟨f.owner.isLt,small,j.ledger.state.timestamp.isLt,paid⟩

/-- Storage membership is a property of the frame alone. -/
def pairsIn (ps : List (Nat × Nat)) (f : Frame) := (pairs f).all ps.contains

theorem pairsIn.sound {ps f} (h : pairsIn ps f = true) (j : State) :
    ∀ m, Exchange.Decodes m (Pure.input f) →
      Exchange.Uses (fun a b => (a,b) ∈ ps) (context j f) (Pure.input f) m :=
  covered (fun _ mem => List.contains_iff_mem.mp (List.all_eq_true.mp h _ mem)) j

/-- The policy applies to decoded calls, including rejected and reverted visits. -/
def inBook (ps : List (Nat × Nat)) (j : State) (f : Frame) : Bool :=
  ambientOK j f && pairsIn ps f

theorem inBook.sound {ps j f} (h : inBook ps j f = true) :
    Inputs (fun a b => (a,b) ∈ ps) j f := by
  obtain ⟨env,fit⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨ambientOK.sound env,pairsIn.sound fit j⟩

/-- For an externally supplied scope, independently check its coverage. -/
def admitsFrame (frames : List Frame) (j : State) (f : Frame) : Bool :=
  ambientOK j f &&
    (pairs f).all (fun p => decide (scopeOf frames p.1 p.2))

theorem inputsOfMember {fs : List Frame} {j f} (mem : f ∈ fs) (a : (Exchange.ambient j f).Valid) :
    Inputs (scopeOf fs) j f :=
  ⟨a,covered (fun _ h => List.mem_flatMap.mpr ⟨f,mem,h⟩) j⟩

theorem admitsFrame.sound {frames j f} (h : admitsFrame frames j f = true) :
    Inputs (scopeOf frames) j f := by
  simp only [admitsFrame,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨ambientOK.sound h.1,covered h.2 j⟩

end Hence.Market.Replay
