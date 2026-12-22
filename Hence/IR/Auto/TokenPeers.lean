import Hence.IR.Auto.UniqueCells
import Hence.IR.Auto.ServicePeers
import Hence.IR.Auto.TokenReceipts
import Hence.Token.Scope

/-! Infer a token's entire footprint from entered frames, including calls
    hidden by reverted ancestors. Check the pre-state once for the union
    of all keys. No global injectivity assumption about slot hashing. -/
namespace Hence.IR.Auto.TokenPeers
open World World.Execution ServiceReplay
open DSL.Examples.Token (Reachable)
attribute [local irreducible] Token.Cell.slot Token.Cell.key Token.code
set_option maxHeartbeats 500000

/-- Only the caller, value and calldata matter for key discovery.
    The actual journal and gas are supplied when certifying each frame. -/
def boundary (f : Frame) : Token.Boundary :=
  {message := ⟨Pure.input f,{caller := f.sender.val},f.gas⟩, warm := fun _ => false}

def calls (target : Address) (qs : List RecordedCall) : List Token.Boundary :=
  qs.flatMap fun q =>
    (if q.frame.owner == target then [boundary q.frame] else []) ++
    (q.receipt.observed.filter fun o =>
    decide (o.frame.owner = target)).map fun o => boundary o.frame

def ready (target : Address) (keys : Token.Scope) (j : State) (s : DSL.State) :=
  j.ledger.code target = Token.code ∧ Reachable s ∧ Token.Represents keys (project j target) s

def post (keys : Token.Scope) (j : State) (f : Frame) (a : Outcome) (s t : DSL.State) :=
  TokenReceipts.Inputs keys s j f ∧ TokenReceipts.Post keys s j f a ∧
    Token.Explains (j.ledger.code f.codeAt) keys (Token.External.message j f) (project j f.owner) s t

def peer (target : Address) (keys : Token.Scope) : LeafSpec DSL.State where
  target := target
  accepts f := ∀ (j : State) m, Token.Decodes m (Pure.input f) →
    Token.Covers keys (Pure.input f) (context j f) m
  ready := ready target keys
  post := post keys
  transport := by
    rintro j k s ⟨image,valid,rep⟩ code slots
    refine ⟨code.trans image,valid,?_⟩
    intro c live
    exact (congrFun slots c.slot).trans (rep c live)
  certify := by
    rintro j f a s ⟨image,valid,rep⟩ own atCode scope _ ran
    have input : TokenReceipts.Inputs keys s j f :=
      ⟨valid,by rw [own]; exact rep,scope j⟩
    have result := TokenReceipts.executed ran (atCode ▸ image) input
    obtain ⟨t,desc,next,after⟩ := result.exactHistory
    refine ⟨result.leaf,t,⟨input,result,desc⟩,?_,next,?_⟩
    · rw [result.isolated]
      exact image
    · rw [← own]; exact after

/-- Index physical slots once, then check every logical key against the index. -/
def separate (ks : List Token.Cell) : Bool :=
  SlotIndex.check Token.Cell.slot Token.Cell.key (SlotIndex.unique ks)

private theorem separated {ks : List Token.Cell}
    (h : ∀ a ∈ ks, ∀ b ∈ ks, a.slot = b.slot → a.key = b.key) : Token.separated ks = true := by
  simp only [Token.separated,List.all_eq_true,decide_eq_true_eq]
  intro a ha b hb
  by_cases eq : a.slot = b.slot
  · exact .inl (h a ha b hb eq)
  · exact .inr eq

theorem separate.sound {ks} (h : separate ks = true) : Token.separated ks = true :=
  separated fun _ ha _ hb => SlotIndex.sound h (SlotIndex.mem_unique.mpr ha) (SlotIndex.mem_unique.mpr hb)

theorem separate.conflict {ks} (bad : separate ks ≠ true) :
    ∃ a ∈ ks, ∃ b ∈ ks, a.slot = b.slot ∧ a.key ≠ b.key := by
  obtain ⟨a,ha,b,hb,fail⟩ := SlotIndex.conflict (Bool.eq_false_iff.mpr bad)
  exact ⟨a,SlotIndex.mem_unique.mp ha,b,SlotIndex.mem_unique.mp hb,fail⟩

variable {target creator : Address} {extra : List Token.Cell} {s : DSL.State}
  {qs : List RecordedCall} {j k : State} {inputs : List Request}

def cells (target creator : Address) (extra : List Token.Cell) (qs : List RecordedCall) :=
  Token.cells creator.val (calls target qs) extra

def check (target creator : Address) (extra : List Token.Cell) (s : DSL.State)
    (j : State) (qs : List RecordedCall) : Bool :=
  let ks := cells target creator extra qs
  decide (Calls.precompile target = false ∧ j.ledger.code target = Token.code) &&
    (qs.all fun q => q.frame.owner != target || q.frame.codeAt == target) &&
    !(calls target qs).isEmpty &&
    SlotIndex.validate Token.Cell.slot Token.Cell.key ks (j.ledger.state.current target) (fun c => s c.key)

/-- The address must actually be reached. No coverage claim is obtained
    by listing an unrelated installed token. -/
def Certified (target creator : Address) (extra : List Token.Cell) (s : DSL.State)
    (j : State) (qs : List RecordedCall) (k : State) : Prop :=
  let ks := cells target creator extra qs
  Calls.precompile target = false ∧ j.ledger.code target = Token.code ∧
    calls target qs ≠ [] ∧ Token.separated ks = true ∧ Reachable s ∧
    Token.Represents (Token.tracked ks) (project j target) s ∧
    Linked (peer target (Token.tracked ks)) s qs k

/-- Link any represented initial book against exactly the inferred keys.
    A separate coverage claim can require the token to have been called. -/
theorem linkedOn {ks : List Token.Cell} (initial : ready target (Token.tracked ks) j s)
    (played : driveJournal j inputs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.owner = target → q.frame.codeAt = target)
    (apart : Token.separated ks = true)
    (within : ∀ b ∈ calls target qs, ∀ cell ∈ b.message.touched, cell ∈ ks) :
    Linked (peer target (Token.tracked ks)) s qs k := by
  have cover (f : Frame) (mem : boundary f ∈ calls target qs) :
      (peer target (Token.tracked ks)).accepts f := by
    intro journal m dec
    have covers := (Token.supportedBy apart (within _ mem) f.sender.isLt).2 m dec
    cases m <;> exact covers
  refine link _ initial played ?_ ?_
  · intro q hq own
    change q.frame.owner = target at own
    refine ⟨direct q hq own,cover q.frame ?_⟩
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_append_left _ (by simp [own])⟩
  · intro q hq o ho own
    apply cover o.frame
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_append_right _ (List.mem_map.mpr
      ⟨o,List.mem_filter.mpr ⟨ho,decide_eq_true own⟩,rfl⟩)⟩

/-- Link any represented initial book against exactly the inferred keys.
    A separate coverage claim can require the token to have been called. -/
theorem linkedOfCells (initial : ready target (Token.tracked (cells target creator extra qs)) j s)
    (played : driveJournal j inputs = some (qs,k))
    (direct : ∀ q ∈ qs, q.frame.owner = target → q.frame.codeAt = target)
    (apart : Token.separated (cells target creator extra qs) = true) :
    Linked (peer target (Token.tracked (cells target creator extra qs))) s qs k :=
  linkedOn initial played direct apart (fun b hb _ hk =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,hb,hk⟩))

theorem check.sound (valid : Reachable s) (played : driveJournal j inputs = some (qs,k))
    (ok : check target creator extra s j qs = true) :
    Certified target creator extra s j qs k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨native,installed⟩,direct⟩,seen⟩,bindings⟩ := ok
  obtain ⟨sep,matchesAll⟩ := SlotIndex.validate.sound bindings
  have apart := separated sep
  have rep : Token.Represents (Token.tracked (cells target creator extra qs)) (project j target) s :=
    by
      intro c mem
      change j.ledger.state.current target c.slot = s c.key
      exact matchesAll c mem
  refine ⟨native,installed,(by intro h; rw [h] at seen; contradiction),apart,valid,rep,
    linkedOfCells ⟨installed,valid,rep⟩ played ?_ apart⟩
  intro q hq own
  simpa [own] using List.all_eq_true.mp direct q hq

/-- Resolve the initial book from the verified CREATE prefix. This pass
    checks all named token instances against the same executed journal. -/
def deployed (creator : Address) (targets : List Address) (j : State)
    (qs : List RecordedCall) : Bool :=
  creator.val != 0 && !targets.isEmpty &&
    targets.all fun x => check x creator [] (DSL.Examples.Token.deployed creator.val) j qs

theorem deployed.sound {targets} (played : driveJournal j inputs = some (qs,k))
    (pass : deployed creator targets j qs = true) :
    targets ≠ [] ∧ ∀ x ∈ targets,
      Certified x creator [] (DSL.Examples.Token.deployed creator.val) j qs k := by
  simp only [deployed,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,bne_iff_ne] at pass
  exact ⟨fun h => by simpa [h] using pass.1.2,fun x mem =>
    check.sound (DSL.Examples.Token.initial creator.isLt pass.1.1) played (pass.2 x mem)⟩

end Hence.IR.Auto.TokenPeers
