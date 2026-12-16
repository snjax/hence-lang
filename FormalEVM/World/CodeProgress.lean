import FormalEVM.World.CodeCoverage
import FormalEVM.World.ExecutionHistory

/-! Totality of the interpreter for a checked runtime. The only dynamic
    premise concerns direct children reached by actual execution prefixes.
    It includes neither a parent receipt nor an assumption of success. -/
namespace FormalEVM.World.Execution.Coverage
open Calls

inductive Reached (root : Process) : Process → Prop where
  | start : Reached root root
  | next {p q} : Reached root p → step p = .next q → Reached root q
  | returned {p t a} : Reached root p → step p = .enter t →
      run t.entry t.child = some a → Reached root (resume t a)

def Children (j : State) (f : Frame) : Prop :=
  ∀ ⦃p t⦄, Reached (Execution.start j f) p → step p = .enter t →
    ∃ a, run t.entry t.child = some a

variable {root p q : Process} {t : Call} {j : State} {f : Frame} {code : Bytes}
  {allowed : Nat → Bool}

theorem Reached.images (h : Reached root p) : p.journal.ledger.code = root.journal.ledger.code := by
  induction h with
  | start => rfl
  | next _ move ih => exact (next_code move).trans ih
  | returned _ move ran ih => exact (resume_code move ran).trans ih

theorem Reached.same (h : Reached root p) : image p = image root := by
  induction h with
  | start => rfl
  | next _ move ih => exact (next_image move).trans ih
  | returned _ move ran ih => exact (resume_image move ran).trans ih

private theorem successor (move : step p = .next q) :
    q.cpu.pc = p.cpu.pc + 1 + EVM.width ((image p)[p.cpu.pc]?.getD 0).toNat ∨
    q.cpu.pc ∈ EVM.jumpdests (image p) := by
  unfold step at move
  split at move
  · rename_i _ _ _ _ localStep
    unfold advance at move
    split at move <;> cases move
    exact EVM.step_destination localStep
  · split at move <;> contradiction
  · contradiction
  · exact .inl (extra_destination move)

theorem Reached.covered (h : Reached (Execution.start j f) p) (cert : scan allowed 0 code = true)
    (installed : j.ledger.code f.codeAt = code) : Covered allowed code p.cpu.pc := by
  induction h with
  | start => exact first cert
  | next before move ih =>
    have pc := successor move
    rw [before.same.trans installed] at pc
    rcases pc with nextPC | dest
    · rw [nextPC]; exact advancePC ih
    · exact jump cert dest
  | @returned parent ticket a before move _ ih =>
    rw [call_destination move a, before.same.trans installed]
    exact advancePC ih

private theorem supported (h : opcode ((image p)[p.cpu.pc]?.getD 0).toNat = true) :
    step p ≠ .unsupported := by
  intro bad
  unfold step at bad
  split at bad
  · unfold advance at bad; split at bad <;> contradiction
  · split at bad <;> contradiction
  · contradiction
  · rename_i failed
    rcases Bool.or_eq_true_iff.mp h with localOp | extraOp
    · exact EVM.supported_step localOp failed
    · exact supported_extra extraOp bad

/-- Fuel is justified by gas, even if execution loops or a child fails. -/
theorem run_total (cert : accepts code = true) (installed : j.ledger.code f.codeAt = code)
    (native : precompile f.codeAt = false) (external : Children j f) :
    ∃ a, run j f = some a := by
  suffices all : ∀ n, ∀ {p}, Reached (Execution.start j f) p → p.env.gas < n → ∃ a, eval j p = some a by
    obtain ⟨a,done⟩ := all (f.gas+1) .start (Nat.lt_succ_self _)
    exact ⟨a, run_of_path native (Path.refl _) done⟩
  intro n
  induction n with
  | zero => intro _ _ gas; omega
  | succ n ih =>
    intro p reached gas
    cases move : step p with
    | halt e left => exact ⟨_,halt move j⟩
    | next q =>
      rw [eval_next move]
      exact ih (reached.next move) (Nat.lt_of_lt_of_le (next_lt move) (Nat.le_of_lt_succ gas))
    | enter t =>
      obtain ⟨a,ran⟩ := external reached move
      have entered := entered_step move
      rw [eval_enter entered,ran,Option.bind_some]
      exact ih (reached.returned move ran)
        (Nat.lt_of_lt_of_le (decrease entered (a:=a) (metered ran)) (Nat.le_of_lt_succ gas))
    | unsupported =>
      exfalso
      refine supported ?_ move
      rw [reached.same.trans installed]
      exact current (reached.covered (allowed:=opcode) cert installed) rfl

end FormalEVM.World.Execution.Coverage
