import FormalEVM.V1.System
import FormalEVM.V1.QuoteReceipt

namespace FormalEVM.V1
open World World.Execution DSL.Examples.V1
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def message (m : Method) (f : Frame) (s : DSL.State) : DSL.Context :=
  {sender := f.sender.val, args := arguments (Pure.input f) m, read := s, static := f.readOnly}

def Admits (m : Method) (f : Frame) (s : DSL.State) :=
  DSL.Examples.V1.admits (method m).name (message m f s)

def amount (f : Frame) := arg (Pure.input f) 4
def limit (f : Frame) := arg (Pure.input f) 36

theorem amount_lt (f : Frame) : amount f < 2^256 := EVM.read_lt 32 _
theorem limit_lt (f : Frame) : limit f < 2^256 := EVM.read_lt 32 _

def dx (d : Direction) (buy : Bool) (f : Frame) (s : DSL.State) :=
  Quote.debit (s d.input) (s d.output) buy.toNat (amount f)

def dy (d : Direction) (buy : Bool) (f : Frame) (s : DSL.State) :=
  Quote.credit (s d.input) (s d.output) buy.toNat (amount f)

def result (buy : Bool) (x y : Nat) := if buy then x else y

def exchange (d : Direction) (buy : Bool) (f : Frame) (s : DSL.State) :=
  let x := dx d buy f s
  let y := dy d buy f s
  settledPlan d f.sender.val x y (result buy x y)

def orderFor (d : Direction) (buy : Bool) (f : Frame) (s : DSL.State) :=
  Order.trade (dx d buy f s) (dy d buy f s) (s d.input) (s d.output) d.inAsset buy.toNat

variable {k : Scopes} {j : State} {f : Frame} {z : System} {s : DSL.State}
    {d : Direction} {buy : Bool}

theorem trade_args (d : Direction) (buy : Bool) (f : Frame) :
    arguments (Pure.input f) (Quote.trade d buy) = [amount f,limit f] := by
  cases d <;> cases buy <;> rfl

theorem trade_admitted (h : Linked k j z) (atPool : AtPool f)
    (good : Quote.Allowed f buy (z.pool d.input) (z.pool d.output))
    (rw : f.readOnly = false) :
    Admits (Quote.trade d buy) f z.pool replies (exchange d buy f z.pool).toOutcome
      (d.update z.pool (dx d buy f z.pool) (dy d buy f z.pool)) := by
  rw [Admits,message,trade_args]
  exact (Quote.success_iff (d := d) h.valid atPool.fixed good rw).mpr ⟨rfl,rfl⟩


private theorem lengths {pool caller x y n l : Nat} {buy : Bool}
    (bound : y ≤ 10^24) (wire : n < 2^256) (fit : l < 2^256)
    (good : Quote.allowed pool caller x y buy.toNat n l) :
    Quote.debit x y buy.toNat n < 2^256 ∧ Quote.credit x y buy.toNat n < 2^256 ∧
    Quote.credit x y buy.toNat n ≤ y := by
  cases buy
  · change caller ≠ pool ∧ 0 < x ∧ 0 < l ∧ l ≤ exactIn x y n at good
    have small : exactIn x y n ≤ y := by
      by_cases empty : y = 0
      · simp [exactIn,empty]
      exact Nat.le_of_lt (input_bound good.2.1 (Nat.pos_of_ne_zero empty) n)
    exact ⟨wire,Nat.lt_of_le_of_lt small (Nat.lt_of_le_of_lt bound (by decide : 10^24 < 2^256)),small⟩
  · change caller ≠ pool ∧ 0 < x ∧ 0 < n ∧ n < y ∧ exactOut x y n ≤ l at good
    exact ⟨Nat.lt_of_le_of_lt good.2.2.2.2 fit,wire,Nat.le_of_lt good.2.2.2.1⟩

theorem sizes (f : Frame) (d : Direction) (buy : Bool) (s : DSL.State)
    (bound : s d.output ≤ 10^24)
    (good : Quote.Allowed f buy (s d.input) (s d.output)) :
    dx d buy f s < 2^256 ∧ dy d buy f s < 2^256 ∧ dy d buy f s ≤ s d.output :=
  lengths (buy := buy) bound (amount_lt f) (limit_lt f) good

end FormalEVM.V1
