import Hence.Theory
import Hence.Core.Theory.Deployed

/-! Block times never decrease in a life, so what a deadline has ended does not begin again. -/
open Hence.Core Hence.Core.Spec

hence_import Deadline from "core/theorems/Deadline.hence"

/-- The end is fixed, a bid comes before it and a close not before it. -/
theorem one_call {a b : Deadline.State} {c : Ctx} {m : String} {xs : List (Asked Deadline.State)} (s : Deadline.Step a c m xs b) :
    b.«end» = a.«end» ∧ (m = "bid" → c.time < a.«end») ∧ (m = "close" → a.«end» ≤ c.time) := by
  each_step s <;> simp_all

theorem all_calls {me : Nat} {s t : State} {cs : List Call} (h : Run Deadline.spec me s cs t) (valid : Valid Deadline.spec s) :
    ∀ c ∈ cs, (c.method = "bid" → c.time < (Deadline.model.view s).«end») ∧ (c.method = "close" → (Deadline.model.view s).«end» ≤ c.time) := by
  induction h with
  | nil => nofun
  | @cons s t c cs fits rest ih =>
    have ⟨valid',step⟩ := fits.step (M := Deadline.model) valid
    have same := one_call step
    intro d m
    rcases List.mem_cons.mp m with rfl | m
    · exact same.2
    · have := ih valid' d m
      rw [show (Deadline.model.view c.result.state).«end» = _ from same.1] at this
      exact this

/-- Nobody bids after the close. The source has no check for this: it follows from the order of the block times. -/
theorem no_bid_after_close (h : Life Deadline.spec) {pre post : List Call} {c : Call} (e : h.calls = pre ++ c :: post)
    (bid : c.method = "bid") : ∀ b ∈ pre, b.method ≠ "close" := by
  intro b m close
  have all := all_calls h.run h.birth.1
  have one := (all c (by simp [e])).1 bid
  have two := (all b (by simp [e,m])).2 close
  have := h.time_le e b m
  omega

/-- The creation is not later than any call. -/
example (h : Life Deadline.spec) : ∀ c ∈ h.calls, h.creator.time ≤ c.time := h.after_creation

/-! The search accepts no history that goes back in time. -/
example (a b : Call) (back : b.ctx.time < a.ctx.time) (n : Nat) : ¬ Forward n [a,b] := by
  simp [Forward]; omega
