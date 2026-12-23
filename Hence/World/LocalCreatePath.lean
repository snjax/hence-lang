import Hence.World.LocalCreateStorage

namespace Hence.World.Execution.LocalCreate
open Calls

variable [H : EVM.Hash]

/-- Execute a verified prefix up to an arbitrary continuation, including CREATE.
    The checkpoint and existing observations survive an out-of-gas rollback.
    The continuation is required only if the prefix is affordable. -/
theorem drive_pure {code : Bytes} {i : EVM.Input} {a b : EVM.Frame} {cost fuel : Nat}
    (path : EVM.Path code i a cost b) (entry : State) (p : Process)
    (img : image p = code) (input : Pure.input p.env = i) (cpu : p.cpu = a)
    (room : p.env.gas < fuel) {result : Option Outcome}
    (tail : cost ≤ p.env.gas → ∀ n, p.env.gas - cost < n →
      drive entry n (next p cost b p.journal) = result) :
    drive entry fuel p =
      if p.env.gas < cost then some ⟨entry, .exception, 0, p.observations⟩ else result := by
  apply drive_storage (EVM.Storage.Path.ofPure path) entry p img input rfl cpu rfl room
  simpa only [applyStorage, patch_project, next] using tail

variable {code : Bytes} {f : Frame} {j : State} {cost : Nat} {a : EVM.Frame}

theorem run_pure (path : EVM.Path code (Pure.input f) {} cost a)
    (img : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false)
    {result : Option Outcome}
    (tail : cost ≤ f.gas → ∀ n, f.gas - cost < n →
      drive j n (next (start j f) cost a j) = result) :
    run j f = if f.gas < cost then some ⟨j, .exception, 0, []⟩ else result := by
  rw [run, native]
  exact drive_pure path j (start j f) img rfl rfl (Nat.lt_succ_self _) tail

theorem run_revert (path : EVM.Path code (Pure.input f) {} cost a)
    (stop : EVM.step code (Pure.input f) a = .halt 0 true [])
    (img : j.ledger.code f.codeAt = code) (native : precompile f.codeAt = false) :
    run j f = some (if f.gas < cost then ⟨j, .exception, 0, []⟩
                    else ⟨j, .reverted [], f.gas - cost, []⟩) := by
  simpa only [Nat.add_zero, Nat.max_self, ↓reduceIte] using
    run_terminal (EVM.Storage.Path.ofPure path) (EVM.Storage.step_halt stop) img native

end Hence.World.Execution.LocalCreate
