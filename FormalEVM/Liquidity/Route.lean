import FormalEVM.Liquidity.Job
import FormalEVM.Liquidity.CommitLive

namespace FormalEVM.Liquidity.Job
open World World.Execution
set_option maxRecDepth 12000
set_option maxHeartbeats 420000

/-- The paired call site saves its request size on the stack. Only the
    68-byte transfer branches to burn. A 100-byte transferFrom falls through. -/
def routeCost : Job → Nat
  | .provide => 19
  | .remove => 20
  | _ => 0

def routeFrame (t : Job) (f : EVM.Frame) : EVM.Frame := match t with
  | .provide => ⟨1136,f.stack.tail,f.memory⟩
  | .remove => ⟨1321,f.stack.tail,f.memory⟩
  | _ => f

def routed (t : Job) (q : Process) := next q t.routeCost (t.routeFrame q.cpu) q.journal

def finalBudget := Commit.reserve + 20

theorem routeBound (t : Job) : t.routeCost ≤ 20 := by cases t <;> simp [routeCost]

theorem route {p q : Process} {s : DSL.State} {t : Job}
    (h : (t.order p.env s).Kept p q) (installed : image q = code) :
    Straight q t.routeCost (t.routed q) := by
  unfold routed
  apply Straight.unchanged
  rw [installed,h.cpu]
  cases t with
  | seed | trade => exact EVM.Storage.Path.refl _ _
  | provide => exact Prepare.mint _ _ _ _ _ _ _ _
  | remove =>
    exact EVM.Storage.join (Prepare.burn _ _ _ _ _ _ _ _ _) (Prepare.burnDest _ _ _ _ _ _ _ _ _)

end FormalEVM.Liquidity.Job
