import FormalEVM.Proof.LibraryPlacement
import FormalEVM.Proof.Activate
import FormalEVM.World.Series
import FormalEVM.EVM.CreateAddress

namespace FormalEVM.Proof.LibraryClient
open World World.Execution
open EVM.Deployment (initial AccessList accessFee)
open Account (vacant publish launch pricedLaunch)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

structure Sites where
  shared : Address
  direct : Address
  linked : Address

def Sites.allows (s : Sites) (f : Frame) : Prop :=
  f.codeAt = s.shared ∨ f.codeAt = s.direct ∨ f.codeAt = s.linked

structure Ready (s : Sites) (rt loc ext : Bytes) (j : State) : Prop where
  native : ∀ f, s.allows f → Calls.precompile f.codeAt = false
  shared : j.ledger.code s.shared = rt
  direct : j.ledger.code s.direct = loc
  linked : j.ledger.code s.linked = ext

def Preserved (start j : State) :=
  j.ledger.state.current = start.ledger.state.current ∧ j.ledger.balance = start.ledger.balance ∧
  j.ledger.nonce = start.ledger.nonce ∧ j.ledger.code = start.ledger.code

def Receipt (s : Sites) (invoice : EVM.Input → EVM.Bill) (r : LibraryABI.Row)
    (good bad : Nat) (j : State) (_ : Unit) (f : Frame) (o : Outcome) (_ : Unit) : Prop :=
  o.pending.ledger = j.ledger ∧
    ((f.codeAt = s.shared ∧ o = Pure.expected (invoice (Pure.input f)) j f.gas) ∨
     (f.codeAt = s.direct ∧ o = Pure.expected (quote r.id r.method good bad (Pure.input f)) j f.gas) ∨
     (f.codeAt = s.linked ∧ o = report r s.shared j f))

def Lifetime (s : Sites) (invoice : EVM.Input → EVM.Bill) (r : LibraryABI.Row)
    (good bad : Nat) (j : State) :=
  ∀ calls, (∀ i ∈ calls, s.allows i.frame) → ∃ receipts final,
    series calls j = some (receipts,final) ∧
    Explains (fun state _ => Preserved j state) (Receipt s invoice r good bad)
      calls j () receipts final () ∧ Preserved j final

variable {lib : DSL.Contract} {name : String} {init rt locInit loc extInit ext : Bytes}
  {base total lb lt eb et good bad : Nat} {early unknown : EVM.Input → Nat}
  {rs : List LibraryABI.Row} {r : LibraryABI.Row} {s : Sites} {j : State}

theorem report_unchanged (r : LibraryABI.Row) (a : Address) (j : State) (f : Frame) :
    (report r a j f).pending.ledger = j.ledger := by
  unfold report
  split
  · dsimp only
    split
    · rfl
    · unfold finish refuse
      repeat' first | rfl | split
  · unfold refuse
    split <;> rfl

private theorem expected_unchanged (b : EVM.Bill) (j : State) (g : Nat) :
    (Pure.expected (O := Observation) b j g).pending.ledger = j.ledger := by
  unfold Pure.expected
  split <;> rfl

/-- Any mixture of calls to any of the three images, across transactions or
    within one. No precondition on ABI data, gas, static flag or call depth. -/
theorem Ready.history (h : Ready s rt loc ext j)
    (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (pair : Paired lib name s.shared r rt loc ext good bad) :
    Lifetime s (LibraryABI.invoice rs early unknown) r good bad j := by
  let link := fun state (_ : Unit) => Preserved j state
  have preserves {k u} (eq : link k u) (o : Opening) : link (o.enter k) u := eq
  have one {k u f} (eq : link k u) (allowed : s.allows f) :
      ∃ o t, run k f = some o ∧
      Receipt s (LibraryABI.invoice rs early unknown) r good bad k u f o t ∧ link o.pending t := by
    have native := h.native f allowed
    have next {p : State} (same : p.ledger = k.ledger) : link p () := by
      change Preserved _ _ at eq ⊢
      unfold Preserved at *
      rwa [same]
    have code := congrFun eq.2.2.2 f.codeAt
    rcases allowed with ha | hb | hc
    · rw [ha,h.shared] at code
      refine ⟨_,(),cert.installed k f native ?_,⟨expected_unchanged _ _ _, .inl ⟨ha,rfl⟩⟩,
        next (expected_unchanged _ _ _)⟩
      rwa [ha]
    · rw [hb,h.direct] at code
      refine ⟨_,(),pair.direct k f native ?_,⟨expected_unchanged _ _ _, .inr (.inl ⟨hb,rfl⟩)⟩,
        next (expected_unchanged _ _ _)⟩
      rwa [hb]
    · rw [hc,h.linked] at code
      have installed := (congrFun eq.2.2.2 s.shared).trans h.shared
      refine ⟨_,(),pair.linked k f native ?_ installed,
        ⟨report_unchanged _ _ _ _, .inr (.inr ⟨hc,rfl⟩)⟩, next (report_unchanged _ _ _ _)⟩
      rwa [hc]
  intro calls ok
  have start : link j () := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨receipts,final,⟨⟩,steps,proof,last⟩ := explainSeries
    (linked := link) (step := Receipt s (LibraryABI.invoice rs early unknown) r good bad)
    (allowed := s.allows) @preserves @one start ok
  exact ⟨receipts,final,steps,proof,last⟩

end FormalEVM.Proof.LibraryClient
