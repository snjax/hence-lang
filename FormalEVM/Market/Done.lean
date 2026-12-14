import FormalEVM.Market.Reply
import FormalEVM.World.GateWrites
import FormalEVM.IR.Dispatch

namespace FormalEVM.Market
open World World.Execution
set_option maxRecDepth 32000
set_option maxHeartbeats 550000

theorem doneValid : 1493 ∈ EVM.jumpdests code := by rw [destinations]; decide

/-- Normal completion shared by swaps and deposits. The gas threshold
    includes the transient write, the jump and the ABI return. -/
theorem done {p : Process} {v : Nat} {xs : List Nat} {m : Bytes}
    (img : image p = code) (cpu : p.cpu = ⟨1493,v::xs,m⟩)
    (fits : 0+32 ≤ m.length) (room : xs.length ≤ 1021)
    (rw : p.env.readOnly = false) (j : State) :
    eval j p = Gate.finalResult j p 127 (writeTransient p.journal p.env.owner 0 0)
      (.returned (EVM.write 32 v)) := by
  let q := next p 1 ⟨1494,v::xs,m⟩ p.journal
  let t := Gate.release q
  have arrival : EVM.Path (image p) (Pure.input p.env) p.cpu 1 ⟨1494,v::xs,m⟩ := by
    rw [img,cpu]
    exact .first (g:=1) rfl (by simp; omega) (.refl _)
  have release : Gate.Release (image q) q.cpu.pc := by
    rw [show image q = code from img]
    exact ⟨rfl,rfl,rfl⟩
  have clear : Gate.Linear q 104 t :=
    release.path_rw (by change (v::xs).length ≤ 1022; simp; omega) rw
  have same : image t = code := img
  have jump : EVM.Path (image t) (Pure.input t.env) t.cpu 11 ⟨571,v::xs,m⟩ := by
    rw [same]
    change EVM.Path code _ ⟨1497,v::xs,m⟩ 11 _
    refine .first (g:=3) (b:=⟨1500,571::v::xs,m⟩) (IR.Region.push2 rfl rfl)
      (by simp; omega) ?_
    exact Gate.jump rfl replyValid (by simp; omega)
  have path := ((Gate.Linear.pure arrival).trans clear).trans (Gate.Linear.pure jump)
  exact path.finish (reply (by exact same) rfl fits (by omega) j)

end FormalEVM.Market
