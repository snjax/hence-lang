import FormalEVM.Market.Exact
import FormalEVM.World.Send

namespace FormalEVM.Market.Exact
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

/-- Value call with a success-only continuation, retaining the full child tree
    and actual gas available at each failure site. -/
def send (j : State) (p : Process) (to : Address) (amount : Nat) (xs : List Nat)
    (k : Process → Option Outcome) : Option Outcome :=
  if Send.invalid p to amount then some ⟨j,.exception,0,p.observations⟩
  else if Send.denied p amount then Gate.rejected j (Send.declined p to amount xs) 21
  else (run (Send.entry p to amount) (Send.child p to amount)).bind fun a =>
    let q := Send.finish p to amount xs a
    if a.exit.success then low j q 16 (k (Send.proceed q xs))
    else Gate.rejected j q 21

theorem payment {p : Process} {to : Address} {amount reject : Nat} {xs : List Nat}
    (site : Send.Site p to amount xs) (guard : Send.Guard (image p) p.cpu.pc reject)
    (j : State) (k : Process → Option Outcome)
    (cont : ∀ a, run (Send.entry p to amount) (Send.child p to amount) = some a →
      a.exit.success = true →
      let q := Send.proceed (Send.finish p to amount xs a) xs
      eval j q = k q) : eval j p = send j p to amount xs k := by
  rw [site.checked guard j, send]
  split
  · rfl
  split
  · rfl
  apply bind
  intro a ran
  cases ok : a.exit.success with
  | false => rfl
  | true => exact congrArg (low j _ 16) (cont a ran ok)

end FormalEVM.Market.Exact
