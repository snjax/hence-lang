import FormalEVM.Liquidity.Commit
import FormalEVM.DSL.Examples.LiquidityLP

namespace FormalEVM.Liquidity.Represents
open EVM DSL DSL.Examples.Liquidity
open DSL.Examples.V1 (Direction)

variable {st : Storage.State} {s : DSL.State}

theorem seeded (h : Represents st s) (e : Storage.Env) (a b : Nat) :
    Represents (Commit.seeded e st a b) (seed s e.caller a b) := by
  have next := h.issue (e := e) e.caller a (seed s e.caller a b)
    (by intro i; simp [seed,resize,U,replace,eq_comm])
  exact next.same (by intros; rfl)

/-- The LP load after two stores still observes the original holder's
    balance. The receipt includes warming the slot, irrelevant to the DSL. -/
theorem provided (h : Represents st s) (e : Storage.Env) (who : e.caller < 2^160) (t : Nat) :
    Represents (Commit.provided e st (X s) (Y s) (S s)
      (charge (X s) t (S s)) (charge (Y s) t (S s)) t) (provide s e.caller t) := by
  have next := h.issue (e := e) e.caller (U s e.caller + t) (provide s e.caller t)
    (by intro i; simp [provide,resize,U,replace,eq_comm])
  apply next.same
  intro i _
  rw [← h.units _ who]
  rfl

theorem removed (h : Represents st s) (e : Storage.Env) (t : Nat) :
    Represents (Commit.removed e st (X s) (Y s) (S s)
      (payout (X s) t (S s)) (payout (Y s) t (S s)) (U s e.caller) t)
      (remove s e.caller t) := by
  have next := h.issue (e := e) e.caller (U s e.caller - t) (remove s e.caller t)
    (by intro i; simp [remove,resize,U,replace,eq_comm])
  exact next.same (by intros; rfl)

theorem traded (h : Represents st s) (e : Storage.Env) (d : Direction) (dx dy : Nat) :
    Represents (V1.Commit.traded e st d (s d.input) (s d.output) dx dy) (d.update s dx dy) := by
  have next := h.reserve (e := e) (t := d.update s dx dy)
    (by cases d <;> rfl) (by intro i; cases d <;> rfl)
  exact next.same (by intros; cases d <;> rfl)

end FormalEVM.Liquidity.Represents
