import FormalEVM.Market.StateHistory

/-! Extract the finite LP approval footprint of a history. The keys are
    checked on this footprint, without assuming injectivity of Keccak. -/
namespace FormalEVM.Market.Replay
open World World.Execution IR

-- Use the proved selector table instead of hashing a signature per frame.
private def decoded (m : Exchange.Method) (i : EVM.Input) : Bool :=
  let d := Exchange.method m
  decide (Region.sig i = (Exchange.entry m).tag ∧ Region.allowed (StaticABI.size d) i ∧
    d.toSignature.accepts (StaticABI.args d i) = true)

private theorem decoded_iff (m i) : decoded m i = true ↔ Exchange.Decodes m i := by
  simp only [decoded,decide_eq_true_eq,Exchange.Decodes,StaticABI.Decodes,Exchange.selectors]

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
  decide ((ps.eraseDups.map (fun p => LP.limit p.1 p.2)).Nodup)

def keysOk (frames : List Frame) : Bool := uniqueKeys (frames.flatMap pairs)

theorem keysOk.sound {frames} (h : keysOk frames = true) : LP.Separate (scopeOf frames) := by
  intro a b c d left right eq
  let ps := (frames.flatMap pairs).eraseDups
  let key := fun p : Nat × Nat => LP.limit p.1 p.2
  have nd : (ps.map key).Nodup := of_decide_eq_true h
  obtain ⟨i,hi,pi⟩ := List.mem_iff_getElem.mp (show (a,b) ∈ ps from List.mem_eraseDups.mpr left)
  obtain ⟨k,hk,pk⟩ := List.mem_iff_getElem.mp (show (c,d) ∈ ps from List.mem_eraseDups.mpr right)
  have same := nd.eq_of_getElem_eq (i := i) (j := k)
    (by rwa [List.length_map]) (by rwa [List.length_map])
    (by rw [List.getElem_map,List.getElem_map,pi,pk]; exact eq)
  subst k
  exact Prod.mk.inj (pi.symm.trans pk)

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

/-- Use the actual entry balance including the payment. The owner and
    timestamp are already bounded by their machine types. -/
def admitsFrame (frames : List Frame) (j : State) (f : Frame) : Bool :=
  let a := Exchange.ambient j f
  decide (a.balance < EVM.modulus ∧ a.value ≤ a.balance) &&
    (pairs f).all (fun p => decide (scopeOf frames p.1 p.2))

theorem inputsOfMember {fs : List Frame} {j f} (mem : f ∈ fs) (a : (Exchange.ambient j f).Valid) :
    Inputs (scopeOf fs) j f :=
  ⟨a,covered (fun _ h => List.mem_flatMap.mpr ⟨f,mem,h⟩) j⟩

theorem admitsFrame.sound {frames j f} (h : admitsFrame frames j f = true) :
    Inputs (scopeOf frames) j f := by
  simp only [admitsFrame,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨⟨f.owner.isLt,h.1.1,j.ledger.state.timestamp.isLt,h.1.2⟩,covered h.2 j⟩

end FormalEVM.Market.Replay
