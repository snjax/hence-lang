import FormalEVM.IR.Auto.WorldTotal
import FormalEVM.DSL.Fixed.Read
import FormalEVM.DSL.Fixed.Send

namespace FormalEVM.IR.Auto.Coverage
open EVM World.Execution DSL.Fixed FrameProof

/-- Mixed tables can include empty groups for remote reads or sequences.
Only a group with at least one selected row can require a peer. -/
def localRows {σ : Type} (gs : List (Group σ)) : Bool :=
  gs.all fun g => !g.mode.calls || g.indices.isEmpty

theorem SupportedSeries.ofLocalRows {σ : Type} {addr : World.Address} {code : Bytes}
    {ready : σ → Storage.State → Prop} {ds : List (Endpoint σ)} {gs : List (Group σ)}
    {images : Remote.Images} {calls : List Invocation} (h : localRows gs = true) :
    SupportedSeries addr code ready ds gs images calls := by
  intro i mem j a online same free depth d here hit valid allow g group member active
  have empty : g.indices = [] := by
    simpa [active] using List.all_eq_true.mp h g group
  simp [pick, empty] at member

/-- No hypotheses on peer behavior, even for an arbitrary ledger and history. -/
def NoPeers {σ : Type} (ds : List (Endpoint σ)) (gs : List (Group σ)) : Prop :=
  ∀ addr code ready images calls, SupportedSeries addr code ready ds gs images calls

theorem NoPeers.ofLocalRows {σ : Type} {ds : List (Endpoint σ)} {gs : List (Group σ)}
    (h : localRows gs = true) : NoPeers ds gs :=
  fun _ _ _ _ _ => SupportedSeries.ofLocalRows h

/-- Sequence proofs also cover purely local actions with typed failures.
An empty request policy discharges all peer obligations independently of
the proof mode chosen for each handler. -/
theorem NoPeers.ofDependencies {σ : Type} {ds : List (Endpoint σ)} {gs : List (Group σ)}
    (closed : Dependencies (fun _ _ => False) ds) : NoPeers ds gs :=
  fun _ _ _ _ _ => SupportedSeries.ofDependencies closed (by intros; contradiction)

macro "verify_no_peers " table:ident : tactic =>
  `(tactic| (apply NoPeers.ofDependencies; verify_requests $table:ident with [send, readWord]))

end FormalEVM.IR.Auto.Coverage
