import FormalEVM.IR.Auto.Batch.LedgerMiss
import FormalEVM.IR.Auto.Batch.JournalABI

/-! Check the actual published wire shapes once. Replay the corresponding
dispatch, address-guard or unknown-selector certificate on every rejected
input, without any hypotheses on the frame's gas or initial storage. -/
namespace FormalEVM.IR.Auto.Batch.Leaf.Ledger.Wire
open EVM DSL.Fixed JournalReplay Surface
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

/-- Only inputs matter here. The result can use a separate bytes/string codec. -/
def listed (hs : List Header) :=
  ∀ m ∈ Token.all, ∃ h ∈ hs, h.canonical = (simple m).canonical ∧ h.layout = (simple m).layout

private theorem matchesLP {m : Token.Method} {f : World.Frame}
    (ok : LP.Decodes m (World.Pure.input f)) : matchesHeader (simple m) f = true := by
  obtain ⟨zero,size,tag,clean⟩ := ok
  apply decide_eq_true
  refine ⟨zero,?_,?_,?_⟩
  · cases m <;> exact size
  · cases m <;> exact tag
  · have same : params (simple m) (World.Pure.input f) = Token.arguments m (World.Pure.input f) := by
      cases m <;> rfl
    rw [same]
    have sig : (LP.method m).toSignature.inputs = Token.inputTypes m := by cases m <;> rfl
    unfold DSL.Signature.accepts at clean
    rw [sig] at clean
    have kinds : (simple m).layout = (Token.inputTypes m).map
        (fun t => if t = .address then Atom.address else .uint) := by cases m <;> rfl
    unfold Header.accepts
    rw [kinds]
    cases m <;>
      simp [Token.arguments,Token.inputTypes,DSL.Ty.fits,DSL.Fixed.accepts,Atom.accepts] at clean ⊢ <;>
      exact clean

theorem undecoded {hs : List Header} {f : World.Frame}
    (checked : listed hs) (miss : ¬ allows hs f) :
    ∀ m, ¬ LP.Decodes m (World.Pure.input f) := by
  intro m ok
  obtain ⟨h,mem,name,kinds⟩ := checked m (by cases m <;> decide)
  apply miss
  refine ⟨h,mem,?_⟩
  simp only [matchesHeader,Header.accepts,params,name,kinds]
  exact matchesLP ok

variable {M : Type} {hs : List Header}

def accepts (sig : DSL.Signature) (i : Input) : Prop :=
  i.value = 0 ∧ 4 + 32*sig.inputs.length ≤ i.data.length ∧ Region.sig i = methodID sig.canonical

/-- The extra rows use either no words, or a first address optionally
followed by one full word. Any other layout needs a new guard certificate. -/
def covered (hs : List Header) (shared : Token.Method → M) (signature : M → DSL.Signature)
    (callback : M) (guarded methods : List M) :=
  ∀ m ∈ methods, m = callback ∨ m ∈ Token.all.map shared ∨
    ∃ h ∈ hs, h.canonical = (signature m).canonical ∧ h.layout.length = (signature m).inputs.length ∧
      (h.layout = [] ∨ m ∈ guarded ∧ (h.layout = [.address] ∨ h.layout = [.address,.uint]))

def denied (image : Bytes) (i : Input) :=
  ∀ e s, ∃ cost, ∀ gas, Storage.run image i e gas s = Region.denied s cost gas

theorem certify {image : Bytes} {shared : Token.Method → M} {signature : M → DSL.Signature}
    {callback : M} {guarded methods : List M}
    (complete : ∀ m, m ∈ methods)
    (base : listed hs) (extra : covered hs shared signature callback guarded methods)
    (unknown : ∀ i, (∀ m, ¬ accepts (signature m) i) → denied image i)
    (dirty : ∀ {m i}, accepts (signature (shared m)) i → ¬ LP.Decodes m i → denied image i)
    (first : ∀ {m i}, m ∈ guarded → accepts (signature m) i →
      ¬ read 32 (i.data.drop 4) < 2^160 → denied image i) :
    Rejects image (fun f => ¬ accepts (signature callback) (World.Pure.input f) ∧ ¬ allows hs f) := by
  rintro f ⟨localOnly,miss⟩
  by_cases seen : ∃ m, accepts (signature m) (World.Pure.input f)
  · obtain ⟨m,ok⟩ := seen
    rcases extra m (complete m) with rfl | sharedRow | ⟨h,mem,name,len,shape⟩
    · exact absurd ok localOnly
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp sharedRow
      exact dirty ok (undecoded base miss t)
    have bad : ¬ h.accepts (params h (World.Pure.input f)) = true := by
      intro clean
      apply miss
      refine ⟨h,mem,decide_eq_true ⟨ok.1,?_,?_,clean⟩⟩
      · rw [len]; exact ok.2.1
      · rw [name]; exact ok.2.2
    unfold Header.accepts params at bad
    rcases shape with empty | ⟨hasGuard,kinds⟩
    · rw [empty] at bad
      exact absurd rfl bad
    apply first hasGuard ok
    intro clean
    apply bad
    rcases kinds with layout | layout <;> rw [layout]
    · change (decide (read 32 ((World.Pure.input f).data.drop 4) < 2^160) && true) = true
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true clean,rfl⟩
    · have w : read 32 ((World.Pure.input f).data.drop 36) < 2^256 := read_lt 32 _
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true clean,Bool.and_eq_true_iff.mpr ⟨decide_eq_true w,rfl⟩⟩
  · exact unknown _ (fun m ok => seen ⟨m,ok⟩)

end FormalEVM.IR.Auto.Batch.Leaf.Ledger.Wire
