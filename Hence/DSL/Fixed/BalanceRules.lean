import Hence.DSL.Fixed.Bounds
import Hence.DSL.Fixed.Balances
import Hence.DSL.Fixed.Transfer
import Hence.DSL.Fixed.BookSum

/-! Shared account arithmetic for source properties and storage proofs. -/
namespace Hence.DSL.Fixed.BalanceRules

/-- A move is the composition of two resizing steps. The second
uses the intermediate balance even when sender and recipient coincide. -/
theorem Sum.transfer {funds : Nat → Nat} {supply sender to n : Nat}
    (prev : Sum supply funds) (src : sender < 2^160) (dst : to < 2^160) :
    Optional (Sum supply) (transferUnits funds sender to n) := by
  have bound : funds sender ≤ supply := prev.1.bound sender
  unfold transferUnits
  refine Optional.chain Optional.exactSub ?_
  intro paid debit
  have mid := prev.resize (amount := paid) (total := supply - n) src (by omega)
  refine Optional.chain Optional.exactAdd ?_
  intro credited credit
  exact Optional.ret (mid.resize dst (by
    rw [credit.1, Nat.add_comm _ n, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_trans debit.2 bound)]
    try rfl))

theorem issued {owner supply : Nat} (h : owner < 2^160) :
    sumsTo (fun k => if k = owner then supply else 0) supply :=
  Sum.resize Sum.zero h (by simp)

end Hence.DSL.Fixed.BalanceRules

namespace Hence.DSL.Fixed

theorem sumsTo.transfer {funds : Nat → Nat} {supply owner dst amount : Nat}
    (prev : sumsTo funds supply) (src : owner < 2^160) (dest : dst < 2^160) :
    Optional (fun f => sumsTo f supply) (transferUnits funds owner dst amount) :=
  BalanceRules.Sum.transfer prev src dest

end Hence.DSL.Fixed
