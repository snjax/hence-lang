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
  have step (rs : List Answer) (tr : Trace) (xs : List Service.Action) (ts : List Ty) (ys : List Expr) :=
    priceCases (xs := xs) (rs := rs) (tr := tr) (ts := ts) (ys := ys) e hx hy hn
      (fun plan r => r = .success p → p < 2^256 ∧ Eval c vs (Build.result e x y n) p ∧
        plan = run c (live rs tr vs) xs ts ys)
      (fun h => by contradiction) (fun _ fit done h => by cases h; exact ⟨fit,done,rfl⟩) priced
  have facts := step [] [] [] [] []
  exact ⟨facts.1,facts.2.1,fun rs tr xs ts ys => (step rs tr xs ts ys).2.2⟩

end FormalEVM.IR.Auto.ServicePriceStep
