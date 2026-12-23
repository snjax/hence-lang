import Hence.DSL.Fixed.OptionWord

/-! A separate quote type and checked producers with no pool dependencies. -/
namespace Hence.Tests.FixedOptionWord
open DSL.Checked DSL.Fixed

structure Quote where
  requested : Nat
  fee : Nat
  net : Nat
  deriving DecidableEq

private def scaled (x rate : Nat) : Option Nat := do
  div (← mul x rate) 10000

private def quote (amount discount rate fee : Nat) : Option Quote := do
  if fee > 10000 then none
  else
    let input ← sub amount discount
    let gross ← scaled input rate
    if fee = 0 then return ⟨input,0,gross⟩
    let charged ← scaled gross fee
    some ⟨input,charged,← sub gross charged⟩

example {x d r f q} (h : quote x d r f = some q) : q.net < 2^256 := by
  fail_if_success (have : q.requested < 2^256 := by option_word h)
  option_word h

example {x d r f q} (h : quote x d r f = some q) : q.fee < 2^256 := by
  option_word h

example {x d r f a b c} (h : quote x d r f = some ⟨a,b,c⟩) : c < 2^256 := by
  option_word h using (fun q : Quote => InWord q.net)

-- No theorem or hypothesis name for this producer. The unrelated
-- successful call appears later and has an in-range result of its own.
example {x d r f q y} (h : quote x d r f = some q)
    (_ : scaled x r = some y) : q.net < 2^256 := by
  fail_if_success (have : q.requested < 2^256 := by option_word)
  option_word

#guard quote (2^256) 0 0 1 = some ⟨2^256,0,0⟩
#guard quote 300 100 20000 250 = some ⟨200,10,390⟩
#guard quote 300 100 20000 15000 = none
-- Producer equations can be introduced while exploring a continuation.
example {x d r f} : ∀ q, quote x d r f = some q → q.net < 2^256 := by
  intro q hyp
  option_word

#guard quote (2^256) 0 1 1 = none

end Hence.Tests.FixedOptionWord
