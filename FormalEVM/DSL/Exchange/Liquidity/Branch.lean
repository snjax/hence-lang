import FormalEVM.DSL.Exchange.Liquidity.Settle

namespace FormalEVM.DSL.Exchange.Full.Liquidity

theorem ite_and {α : Type} {p q : Prop} [Decidable p] [Decidable q] {x y : α} :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases h : p <;> simp [h]

theorem run_start {c : Context} {ts : List Ty} {rs : List Service.Answer}
    {xs : List Service.Action} {ys : List Expr} :
    (Service.Body.finish xs ys).run ts c {pending := rs} =
      run c (live rs) xs ts ys := rfl

end FormalEVM.DSL.Exchange.Full.Liquidity
