import Hence.World.CodeLive
import Hence.Core.Sound.Warm

/-! Code that stays inside the modelled instructions in every state.

The certificate of a contract shows this for the states that its specification allows. A contract
with a wrong callee can leave these states. Its code is still the certified one, so one scan of the
bytes shows that it neither executes an unknown instruction nor runs foreign code for its own
account. Then the other contracts do not depend on it.

CREATE is left out: what a constructor executes is in the memory and not in the bytes. -/
namespace Hence.Core
open EVM (Bytes Hash)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

namespace Open

/-- The code of the frame passed the scan, and it stands at one of its instructions. -/
structure Within (p : Process) : Prop where
  scanned : Coverage.alive ownOpcode 0 true (image p) = true
  at_ : Coverage.Live ownOpcode (image p) p.cpu.pc

section
variable [H : Hash] {p q : Process} {t : Call} {b : Outcome}

omit H in
theorem Within.allowed (h : Within p) : ownOpcode ((image p)[p.cpu.pc]?.getD 0).toNat = true := by
  exact h.at_.current (by decide)

omit H in
theorem Within.ordinary (h : Within p) : ¬ Creates p := by
  intro c
  unfold Creates at c
  have := h.allowed
  rw [c] at this
  revert this; decide

omit H in
theorem Within.jumps (h : Within p) (same : image q = image p)
    (pc : (q.cpu.pc = p.cpu.pc + 1 + EVM.width ((image p)[p.cpu.pc]?.getD 0).toNat ∧
        Coverage.ends ((image p)[p.cpu.pc]?.getD 0).toNat = false) ∨
      q.cpu.pc ∈ EVM.jumpdests (image p)) : Within q := by
  refine ⟨by rw [same]; exact h.scanned,?_⟩
  rw [same]
  rcases pc with ⟨e,on⟩ | m
  · rw [e]; exact h.at_.advance on
  · exact .jump h.scanned m

theorem Within.next (h : Within p) (act : LocalCreate.step p = .next q) : Within q := by
  rw [step_plain h.ordinary] at act
  refine h.jumps (next_image act) ?_
  cases stop : Coverage.ends ((image p)[p.cpu.pc]?.getD 0).toNat with
  | false => exact (Coverage.successor act).imp_left (⟨·,rfl⟩)
  | true => exact .inr (Coverage.jumps_on act stop)

theorem Within.resume (h : Within p) (act : LocalCreate.step p = .enter t) (same : image (resume t b) = image p) :
    Within (resume t b) := by
  refine h.jumps same (.inl ⟨call_destination (top_enter act) b,?_⟩)
  have go := (begin_entered (entered_step (top_enter act))).1
  unfold dial at go
  dsimp only at go
  split at go <;> try contradiction
  next msg parsed =>
  unfold parse at parsed
  change Coverage.ends ((p.journal.ledger.code p.env.codeAt)[p.cpu.pc]?.getD 0).toNat = false
  split at parsed <;> first
    | contradiction
    | (rename_i op _; rw [op]; rfl)

theorem Within.known (h : Within p) : LocalCreate.step p ≠ .unsupported := by
  rw [step_plain h.ordinary]
  exact Coverage.supported (Bool.and_eq_true_iff.mp h.allowed).1

/-- There are no delegate calls. -/
theorem Within.plain (h : Within p) (act : LocalCreate.step p = .enter t) : t.msg.kind ≠ .delegateCall := by
  have go := (begin_entered (entered_step (top_enter act))).1
  have ok := h.allowed
  unfold dial at go
  dsimp only at go
  split at go <;> try contradiction
  next msg parsed =>
  have kind : t.msg = msg := by
    simp only [invoke] at go
    split at go <;> try contradiction
    split at go <;> try contradiction
    split at go <;> try contradiction
    cases go; rfl
  rw [kind]
  intro how
  unfold ownOpcode at ok
  unfold parse at parsed
  split at parsed
  · cases parsed; cases how
  next op _ => unfold image at ok; rw [op] at ok; exact absurd ok (by decide)
  · cases parsed; cases how
  all_goals cases parsed

/-- A call never runs other code for our account. -/
theorem Within.routed (h : Within p) (act : LocalCreate.step p = .enter t) : t.child.codeAt = t.child.owner := by
  have route := (entered (entered_step (top_enter act))).dispatch
  have plain := h.plain act
  unfold Frame.child at route
  split at route
  · split at route <;> try contradiction
    rw [← Option.some.inj route]
  · rw [← Option.some.inj route]
  next how => exact absurd how plain

/-- CREATE installs code only where there was none. -/
theorem create_codes {value off size : Nat} {rest : List Nat} (h : LocalCreate.create p value off size rest = .next q)
    {c : Address} (solid : p.journal.ledger.code c ≠ []) : q.journal.ledger.code c = p.journal.ledger.code c := by
  unfold LocalCreate.create at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  next free =>
  rcases (finish_next h).2.2.2.2 with same | ⟨code,post,same⟩
  · rw [same]; rfl
  · rw [same]
    change (if c = _ then code else (Ledger.transfer _ _ _ _).code c) = _
    rw [ite_eq_right fun e : c = _ => free (.inr (by rw [← e]; exact solid))]
    unfold Ledger.transfer; split <;> rfl

theorem top_code (h : LocalCreate.step p = .next q) {c : Address} (solid : p.journal.ledger.code c ≠ []) :
    q.journal.ledger.code c = p.journal.ledger.code c := by
  by_cases made : Creates p
  · obtain ⟨_,_,_,_,_,h⟩ := create_step made h; exact create_codes h solid
  · rw [step_plain made] at h; rw [next_code h]

end
end Open
end Hence.Core
