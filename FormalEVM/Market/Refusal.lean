import FormalEVM.Market.Dispatch
import FormalEVM.World.LocalReceipt
import FormalEVM.World.Reject

namespace FormalEVM.Market
open World World.Execution IR
variable {j : State} {f : Frame} {pc : Nat}
set_option maxRecDepth 24000
set_option maxHeartbeats 300000

def Refusal (j : State) (f : Frame) :=
  LocalReceipt j f 415 true [] (project j f.owner)

theorem refuse {g : Nat} (bound : g ≤ 415)
    (stop : run j f = Gate.rejected j (start j f) g) : Refusal j f := by
  refine ⟨g,g,Nat.le_refl _,bound,?_⟩
  rw [stop,patch_project]
  change (if f.gas < g then some (⟨j,.exception,0,[]⟩ : Outcome)
          else some (⟨j,.reverted [],f.gas-g,[]⟩ : Outcome)) = _
  split <;> rfl

theorem refusedAt (free : j.ledger.state.transient f.owner 0 = 0)
    (go : run j f = continueAt j f pc) (bound : GatedBucket.fee plan f ≤ 255)
    {g : Nat} (limit : g ≤ 160) (stop : eval j (entered j f pc) = Gate.rejected j (entered j f pc) g) :
    Refusal j f := by
  refine refuse (g:=GatedBucket.fee plan f + g) (by omega) ?_
  rw [go,continueAt,ite_eq_left free]
  have gas : (entered j f pc).env.gas = f.gas - GatedBucket.fee plan f := rfl
  have seen : (entered j f pc).observations = [] := rfl
  rw [stop]
  simp only [Gate.rejected,gas,seen,Nat.sub_sub]
  generalize GatedBucket.fee plan f = cost
  change _ = if f.gas < cost + g then some (⟨j,.exception,0,[]⟩ : Outcome)
    else some (⟨j,.reverted [],f.gas-(cost+g),[]⟩ : Outcome)
  split
  · rw [ite_eq_left (by omega)]
  next enough => simp only [show f.gas - cost < g ↔ f.gas < cost+g by omega]

theorem enteredImage (img : j.ledger.code f.codeAt = code) (pc : Nat) :
    image (entered j f pc) = code := by
  have same (g : Nat) (b : EVM.Frame) : image (next (start j f) g b j) = j.ledger.code f.codeAt := rfl
  exact (same _ _).trans img

theorem enteredInput (j : State) (f : Frame) (pc : Nat) :
    Pure.input (entered j f pc).env = Pure.input f := by
  have same (g : Nat) (b : EVM.Frame) : Pure.input (next (start j f) g b j).env = Pure.input f := rfl
  exact same _ _

end FormalEVM.Market
