import FormalEVM.Stable.SeedPaths
import FormalEVM.Stable.Entry
import FormalEVM.DSL.Examples.StableShape
import FormalEVM.World.StraightStorage

namespace FormalEVM.Stable
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 12000

def swap : Route → Method
  | .ab => .swapAB | .ac => .swapAC | .ba => .swapBA
  | .bc => .swapBC | .ca => .swapCA | .cb => .swapCB

theorem swap_method (d : Route) : method (swap d) = Terms.method d := by
  cases d <;> rfl

def selected (d : Route) : EVM.Frame := ⟨548,[d.input,d.output,d.third],[]⟩

theorem swapPath (d : Route) (i : EVM.Input) (e : EVM.Storage.Env) (s : EVM.Storage.State) :
    EVM.Storage.Plain code i e (body i (swap d)) s 20 (selected d) s := by
  cases d with
  | ab => exact Seed.ab i e s
  | ac => exact Seed.ac i e s
  | ba => exact Seed.ba i e s
  | bc => exact Seed.bc i e s
  | ca => exact Seed.ca i e s
  | cb => exact Seed.cb i e s

def setupCost (d : Route) := entryCost (swap d) + 20
def pricing (j : State) (f : Frame) (d : Route) :=
  point j f (setupCost d) (selected d)

theorem beginPrice {j : State} {f : Frame} {d : Route} (installed : j.ledger.code f.codeAt = code)
    (free : Free j f) (ok : Decodes (swap d) (Pure.input f)) :
    (setupCost d ≤ f.gas → Path (start j f) (pricing j f d)) ∧
    (f.gas < setupCost d → eval j (start j f) = some ⟨j,.exception,0,[]⟩) := by
  let p := beginBody j f (swap d)
  have lead := enter installed free ok
  have path : Straight p 20 (next p 20 (selected d) j) := by
    apply Straight.unchanged
    rw [show image p = code from installed]
    exact swapPath d _ _ _
  unfold setupCost
  by_cases low : f.gas < entryCost (swap d)
  · exact ⟨fun _ => by omega, fun _ => lead.2 low⟩
  have reached := lead.1 (Nat.le_of_not_gt low)
  have gas : p.env.gas = f.gas - entryCost (swap d) := rfl
  constructor
  · intro enough
    apply reached.trans
    simpa only [next,p,beginBody,pricing,setupCost,point,Nat.sub_sub] using path.path (by omega)
  · intro stop
    exact reached j _ (path.low (by omega) j)

end FormalEVM.Stable
