import Hence.World.CodeProgress

/-! A loop, dynamic jump or exceptional halt needs no hand-supplied
    execution bound. For call-free code the child obligation is empty. -/
namespace Hence.World.Execution.Coverage
open Calls
variable {j : State} {f : Frame} {code : Bytes}

private theorem weaken {k : Nat} (ok : scan localOpcode k code = true) :
    scan opcode k code = true := by
  induction code generalizing k with
  | nil => rfl
  | cons b rest ih =>
    cases k with
    | succ k => exact ih ok
    | zero =>
      simp only [scan,localOpcode,Bool.and_eq_true] at ok ⊢
      exact ⟨ok.1.1.1.1,ih ok.2⟩

theorem noEntry {p t} (op : localOpcode ((image p)[p.cpu.pc]?.getD 0).toNat = true)
    (move : step p = .enter t) : False := by
  have parsed := (entered (entered_step move)).opcode
  unfold parse at parsed
  unfold image at op
  split at parsed <;> first | contradiction | simp_all only [localOpcode, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]

theorem noChild (cert : localOnly code = true) (installed : j.ledger.code f.codeAt = code)
    {p t} (reached : Reached (start j f) p) (move : step p = .enter t) : False := by
  have op := current (reached.covered (allowed:=localOpcode) cert installed) rfl
  rw [← reached.same.trans installed] at op
  exact noEntry op move

theorem local_total (cert : localOnly code = true) (installed : j.ledger.code f.codeAt = code)
    (native : precompile f.codeAt = false) :
    ∃ a, run j f = some a :=
  run_total (weaken (k:=0) cert) installed native fun _ _ h move =>
    (noChild cert installed h move).elim

end Hence.World.Execution.Coverage
