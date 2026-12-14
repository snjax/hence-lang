import FormalEVM.IR.Auto.GroupEffect
import FormalEVM.World.ExecutionHistory

/-! Reuse a complete deployment certificate at every frame, including frames
following reverts and at transaction boundaries. These are partial-correctness
rules. An unsupported external child yields no receipt and no series. -/
namespace FormalEVM.World.Execution

theorem explainSupported {α : Type} {linked : State → α → Prop}
    {step : State → α → Frame → Outcome → α → Prop} {allowed : Frame → Prop}
    (preserves : ∀ {j z}, linked j z → ∀ o : Opening, linked (o.enter j) z)
    (one : ∀ {j z f a}, linked j z → allowed f → run j f = some a →
      ∃ t, step j z f a t ∧ linked a.pending t)
    {j final : State} {z : α} {calls : List Invocation} {receipts : List Outcome}
    (h : linked j z) (ok : ∀ i ∈ calls, allowed i.frame)
    (ran : series calls j = some (receipts,final)) :
    ∃ last, Explains linked step calls j z receipts final last ∧ linked final last := by
  induction calls generalizing j z receipts with
  | nil =>
    rw [series] at ran
    cases ran
    exact ⟨_, .nil h,h⟩
  | cons i rest ih =>
    have enter : linked (i.enter j) z := by
      unfold Invocation.enter
      split
      · exact h
      · exact preserves h _
    rw [series] at ran
    cases exec : run (i.enter j) i.frame with
    | none => rw [exec] at ran; contradiction
    | some a =>
      obtain ⟨t,proof,next⟩ := one enter (ok i (by simp)) exec
      simp only [exec, bind, Option.bind] at ran
      cases more : series rest a.pending with
      | none => rw [more] at ran; contradiction
      | some pair =>
        obtain ⟨out,last⟩ := pair
        rw [more] at ran
        cases ran
        obtain ⟨_,steps,post⟩ := ih next (fun b hb => ok b (by simp [hb])) more
        exact ⟨_,.cons h enter exec proof steps,post⟩

end FormalEVM.World.Execution

namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof

variable {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop} {addr : World.Address}
    {a : σ} {j final : State} {f : World.Frame} {o : Outcome}

/-- Source-level and storage conditions needed for repeated invocation.
No assumption is made on the calls or their returned words. -/
structure Closed (ready : σ → Storage.State → Prop)
    (encode : σ → List Nat) (ds : List (Endpoint σ)) : Prop where
  fits : ∀ {a s}, ready a s → Fits encode a s
  openTxn : ∀ {a} {s t : Storage.State}, ready a s → t.current = s.current → ready a t
  post : ∀ {j} {f : World.Frame} {a t d}, d ∈ ds → ready a (project j f.owner) →
    DSL.Fixed.Flow.All (fun r => Applied encode (project j f.owner) r.state t →
      ready r.state t) (Remote.program d a j f)

def Online (addr : World.Address) (c : Bytes) (ready : σ → Storage.State → Prop)
    (j : State) (a : σ) : Prop := j.ledger.code addr = c ∧ ready a (project j addr)

def Direct (addr : World.Address) (f : World.Frame) : Prop :=
  f.codeAt = addr ∧ f.owner = addr

theorem Complete.next (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (closed : Closed ready encode ds)
    (initial : Online addr c ready j a) (direct : Direct addr f)
    (actual : run j f = some o) :
    ∃ b, Step ds encode j a f o b ∧ Online addr c ready o.pending b := by
  obtain ⟨image,own⟩ := direct
  rw [← own] at image initial ⊢
  obtain ⟨img,pre⟩ := initial
  have post := (watchRun (protect := fun _ _ _ => True)
    (fun _ _ => trivial) rfl actual).2.2
  obtain ⟨b,step⟩ := ok.step supply (by rw [image,img]) image pre (closed.fits pre) actual
  refine ⟨b,step,(congrFun post _).trans img,?_⟩
  cases step with
  | abort _ rollback => exact rollback.symm ▸ pre
  | commit mem _ _ _ _ _ path _ change _ =>
    exact (closed.post mem pre).success path change

theorem Complete.history (ok : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) (closed : Closed ready encode ds)
    {calls : List Invocation} {receipts : List Outcome}
    (initial : Online addr c ready j a)
    (direct : ∀ i ∈ calls, Direct addr i.frame)
    (actual : series calls j = some (receipts,final)) :
    ∃ b, Explains (Online addr c ready) (Step ds encode) calls j a receipts final b ∧
      Online addr c ready final b := by
  exact explainSupported (fun h _ => ⟨h.1,closed.openTxn h.2 rfl⟩)
    (ok.next supply closed) initial direct actual

end FormalEVM.IR.Auto.Coverage
