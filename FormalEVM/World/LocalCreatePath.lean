import FormalEVM.World.LocalCreate
import FormalEVM.World.ExecutionOps
import FormalEVM.EVM.Path

namespace FormalEVM.World.Execution.LocalCreate
open Calls

private theorem ordinary {p : Process}
    (pure : EVM.step (image p) (Pure.input p.env) p.cpu ≠ .unsupported) :
    step p = Execution.step p := by
  rw [step, ite_eq_right]
  intro op
  apply pure
  rw [EVM.step]
  dsimp only
  rw [op]
  rfl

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
  induction path generalizing p fuel with
  | refl =>
    simpa [next, ← cpu] using tail (Nat.zero_le _) fuel room
  | @cons a b c g paid h bounds _ ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have act : EVM.step (image p) (Pure.input p.env) p.cpu = .next g b := by
        rw [img,input,cpu,h]
      rw [drive, ordinary (p := p) (by rw [act]; simp), step_pure act, advance]
      by_cases low : p.env.gas < g
      · rw [ite_eq_left (Or.inl low), ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right (by omega)]
        let q := next p g b p.journal
        change drive entry n q = _
        have cont : paid ≤ q.env.gas → ∀ m, q.env.gas - paid < m →
            drive entry m (next q paid c q.journal) = result := by
          intro enough
          change paid ≤ p.env.gas - g at enough
          simpa only [q, next, Nat.sub_sub] using tail (by omega)
        rw [ih q img input rfl (by change p.env.gas - g < n; omega) cont]
        simp only [q, next]
        split <;> split <;> first | rfl | omega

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
  rw [apply_ite some]
  apply run_pure path img native
  intro _ n room
  cases n with
  | zero => omega
  | succ n =>
    let q := next (start j f) cost a j
    have halt : EVM.step (image q) (Pure.input q.env) q.cpu = .halt 0 true [] := by
      rw [show image q = code from img]
      exact stop
    rw [drive, ordinary (p := q) (by rw [halt]; simp), halt_pure halt (Nat.zero_le _)]
    rfl

end FormalEVM.World.Execution.LocalCreate
