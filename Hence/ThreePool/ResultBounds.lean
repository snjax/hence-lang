import Hence.DSL.Fixed.OptionWord
import Hence.ThreePool.Words

/-! Pool-specific vector and iteration rules for checked word arithmetic. -/
namespace Hence.ThreePool.ResultBounds
open DSL.Fixed DSL.ThreePool DSL.ThreePool.Math
export DSL.Fixed.OptionWord (source fromSuccess)

/-- Only the zero-step case returns the seed without passing it through an update. -/
theorem iteration {step : Nat → Option Nat} {n v : Nat}
    (seed : n = 0 → InWord v) (ok : ∀ i, Optional InWord (step i)) :
    Optional InWord (iterate step n v) := by
  induction n generalizing v with
  | zero => rw [iterate]; exact Optional.ret (seed rfl)
  | succ n ih =>
    rw [iterate]
    exact Optional.chain (ok v) fun _ bound =>
      Optional.branch (fun _ => Optional.ret bound) (fun _ => ih (fun _ => bound))

theorem packed {x y z} (a : InWord x) (b : InWord y) (c : InWord z) :
    Triple.Fits ⟨x,y,z⟩ := ⟨a,b,c⟩

macro_rules
  | `(tactic| option_word_rule) => `(tactic| first
    | with_reducible exact Words.divide
    | ((with_reducible refine iteration ?_ ?_) <;> first
       | with_reducible assumption
       | (intro arg
          first
            | contradiction
            | exact False.elim (Nat.succ_ne_zero _ arg)
            | exact False.elim (Nat.add_one_ne_zero _ arg)
            | exact False.elim (Nat.ne_of_gt (by assumption) arg)
            | skip))
    | (with_reducible refine source Triple.Fits ?_; intro x hx)
    | with_reducible refine Words.indexed ?_
    | with_reducible refine packed ?_ ?_ ?_)

macro_rules
  | `(tactic| option_word_constructor $h) =>
    `(tactic| refine fromSuccess $h (fun n : Change => InWord n.shares) ?_)

theorem mulDiv {x y d r} (h : Math.mulDiv x y d = some r) : r < 2^256 := by option_word h

theorem sub {x y r} (h : DSL.Checked.sub x y = some r) (hx : x < 2^256) : r < 2^256 := by
  option_word h

theorem mint {b u amp rate admin supply d0 net}
    (h : Math.mint b u amp rate admin supply d0 = some net) : net.shares < 2^256 := by option_word h

theorem burn {b a amp fee admin supply net}
    (h : Math.burn b a amp fee admin supply = some net) : net.shares < 2^256 := by option_word h

theorem single {b amp rate supply shares i r}
    (h : Math.single b amp rate supply shares i = some r) : r.1 < 2^256 := by option_word h

theorem exchange {b amp fee admin i j dx r}
    (h : Math.exchange b amp fee admin i j dx = some r) : r.1 < 2^256 := by option_word h

end Hence.ThreePool.ResultBounds
