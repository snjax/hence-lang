import ir.Quote

namespace IR.Pool
open Curve3Pool Curve3Pool.Precision
set_option maxHeartbeats 3000000

-- Observable contract of the quote. The witness v is unrestricted except
-- for the DSL relations. In particular it need not be Newton's last iterate.
def admissibleQuote (o : Order) (ε : Tolerance) (fee q : Nat) : Prop :=
  ∃ v gross, trade o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last)
    o.x v o.z o.d ε ∧ gross+v+1 = o.initial ∧ get_dy gross fee (unit o.j) q

abbrev observed := 9186281806570118582901

theorem uniqueReserve (v gross : Nat) (sum : gross+v+1 = 10^24)
    (fee : get_dy gross 4000000 1 observed) : v = answer := by
  change observed + 4000000 * (gross / 1) / 10000000000 = gross / 1 at fee
  simp only [Nat.div_one,observed] at fee
  unfold answer
  omega

theorem observable : ¬ admissibleQuote exampleOrder ⟨1,0⟩ 4000000 observed := by
  rintro ⟨v,g,tradeOK,sum,fee⟩
  have eq := uniqueReserve v g sum fee
  subst v
  exact exceedsOne tradeOK.2.1

theorem failsFromPC0 :
    ∃ q trace, quote = .ok q trace ∧ ¬ admissibleQuote exampleOrder ⟨1,0⟩ 4000000 q :=
  ⟨_,_,fromPC0,observable⟩

theorem matchesTwo : admissibleQuote exampleOrder ⟨2,0⟩ 4000000 observed := by
  have good := exampleOrder.valid calculation.2.2.2.2.2.2.2
    (show 4000000 ≤ Curve.feeBase by decide) (show 0 ≤ Curve.feeBase by decide)
  exact ⟨exampleOrder.y,exampleOrder.gross,good.2.1,good.2.2.1,good.2.2.2.2.1⟩
end IR.Pool
