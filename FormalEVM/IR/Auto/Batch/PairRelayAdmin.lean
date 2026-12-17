import FormalEVM.IR.Auto.Batch.PairProxy
import FormalEVM.IR.Auto.ProxyAdmin

namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution Proof.Account.Proxy PairHistory

attribute [local irreducible] World.Execution.run eval World.Execution.drive

variable {α β : Type} {left : Model α} {right : Model β} {extend : α → β}
  {previous current : List String} {live : LP.Scope} {z : Sum α β}
  {j : State} {f : World.Frame} {d : Config}

/-- An unlocked gate spends 115 gas before entering the ordinary dispatcher.
    Use its remaining budget for the semantic transition, but use the actual
    execution of the gated image for rollback, including failure in the gate.
    The journal decides separately whether to keep the resulting state. -/
theorem adminNext {keep : Bool}
    (installed : ServiceReplay.Installed d.gatedRuntime j f)
    (free : ¬ Gate.locked j f.owner) (hit : EVM.read 4 f.data = Proof.Account.Proxy.selector)
    (earlier : left.Verified) (later : right.Verified) (reserved : Reserved live tag)
    (migration : Migration previous current left.slots right.slots
      left.pairs right.pairs left.safe right.safe extend)
    (pre : Tracks left right live z (project j f.owner)) :
    ∃ u, Change left right extend d ⟨j, {f with gas := f.gas - 115}, gatedAdminReceipt d j f, keep⟩ z u ∧
      Tracks left right live u (project (gatedAdminReceipt d j f).pending f.owner) := by
  cases success : (gatedAdminReceipt d j f).exit.success with
  | false =>
    have ran := gatedAdminRun installed.native installed.image (Classical.byContradiction free) hit
    exact ⟨z, .failed success, by rw [(Rollback.ofRun ran success).pending]; exact pre⟩
  | true =>
    obtain ⟨allowed, paid⟩ := (activate_iff d j {f with gas := f.gas - 115} hit).mp success
    refine ⟨_, .admin allowed paid, ?_⟩
    apply Tracks.same _ (activated (d := d) (j := j) (f := {f with gas := f.gas - 115}) success)
    cases z with
    | inl a =>
      exact ⟨by simp [Storage.State.store], migration.switch
        (Model.tracks.admin earlier reserved pre.2 _)⟩
    | inr b => exact ⟨by simp [Storage.State.store], Model.tracks.admin later reserved pre.2 _⟩

end FormalEVM.IR.Auto.Batch.PairProxy
