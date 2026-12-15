import FormalEVM.DSL.Exchange.Trade.Price
import FormalEVM.Market.Exact.Common

namespace FormalEVM.IR.Auto.ServicePriceStep
open DSL DSL.Exchange DSL.Exchange.Full DSL.Exchange.Full.Trade DSL.Exchange.Full.Liquidity
open DSL.Service (Answer)

/-- A successful quote discharges the entire arithmetic prefix, leaving the
    trace and remaining replies intact for any continuation. The result
    expression remains valid when that continuation obtains more replies. -/
theorem advance (e : Exact) {c : Context} {vs : List Nat} {x y n : Expr} {u w amount p : Nat}
    (hx : Eval c vs x u) (hy : Eval c vs y w) (hn : Eval c vs n amount)
    (priced : price e u w amount = .success p) :
    p < 2^256 ∧ Eval c vs (Build.result e x y n) p ∧
      ∀ (rs : List Answer) (tr : Trace) (xs : List Service.Action) (ts : List Ty) (ys : List Expr),
        run c (live rs tr vs) (Build.arithmetic e x y n xs) ts ys =
          run c (live rs tr vs) xs ts ys := by
  refine ⟨Market.Direct.quoteFits priced, ?_⟩
  cases e <;> simp only [price] at priced <;> split at priced <;> try contradiction
  all_goals
    rename_i guards
    obtain ⟨hu, hw, top, bottom⟩ := guards
    cases priced
  case' input.isTrue => have nz : u * 1000 ≠ 0 := by omega
  case' output.isTrue => have nz : (w - amount) * 997 ≠ 0 := by omega
  all_goals
    constructor
    · intro tail
      simp [Build.result, Build.top, Build.bottom, Expr.eval, hx tail, hy tail, hn tail, Nat.le_of_lt hw, nz]
    · intro rs tr xs ts ys
      simp [Build.arithmetic, Term.fits, run_check, run_demand,
        Build.result, Build.top, Build.bottom, Expr.eval, hx.now, hy.now, hn.now]
      simp [hw, Nat.ne_of_gt hu, Nat.ne_of_gt (Nat.zero_lt_of_lt hw), Nat.le_of_lt hw, top, bottom, nz]

end FormalEVM.IR.Auto.ServicePriceStep
