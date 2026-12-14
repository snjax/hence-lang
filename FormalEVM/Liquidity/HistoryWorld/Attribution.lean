import FormalEVM.DSL.Examples.LiquidityAttribution
import FormalEVM.Liquidity.HistoryWorld.Growth

namespace FormalEVM.Liquidity.Creation
open World World.Execution HistoryWorld.Growth DSL.Examples.Liquidity
set_option maxRecDepth 13000

/-- A computable decomposition of the change in XY/S² for every live
    interval of a real execution, including changing LP supply. The
    common denominator is 1000 * book.scale * a.weight * b.weight.
    The unit of account is the invariant itself. -/
theorem attribution {pool left right : Request} {calls : List Invocation}
    {rs : List Outcome} {final : State}
    (ok : preflight pool left right calls = true)
    (run : execute pool left right calls = some (rs,final)) (i n : Nat) :
    let a := observe rs i
    let b := observe rs (i+n)
    let qs := window calls rs i n
    let book := a.account qs
    Mark.Unbroken qs → b.Active →
      a.Active ∧ book.result = b ∧ 0 < book.scale ∧
      1000 * (a.product * b.weight) * book.scale + book.fees + book.rounding =
        1000 * (b.product * a.weight) * book.scale ∧
      (book.fees = 0 ↔ ∀ q ∈ qs, q.noTrade) ∧
      (book.rounding = 0 ↔ a.integralPath qs = true) := by
  obtain ⟨s,t,pre,h,before,after⟩ := projection ok run i n
  rw [before,after]
  intro a b qs book uninterrupted live
  have result := h.attribution pre live uninterrupted
  obtain ⟨start,price⟩ := h.epoch pre live uninterrupted
  exact ⟨start,result.last,result.positive,result.balance price.preserved,
    h.columns pre live uninterrupted⟩

end FormalEVM.Liquidity.Creation
