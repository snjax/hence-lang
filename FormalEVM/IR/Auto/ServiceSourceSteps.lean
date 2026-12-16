import FormalEVM.IR.Auto.ServiceGuardPrefix
import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.DSL.Exchange.Trade.Price

/-! Generic source reduction for a known successful reply and a variable
    list of price bounds. A reply advances the response index exactly once.
    Passing the bounds does not consume answers or modify the trace. -/
namespace FormalEVM.IR.Auto.ServiceSourceSteps
open DSL.Service DSL.Exchange.Full DSL.Exchange.Full.Liquidity
open Trade (Eval)
open ServiceLimits (Bound)
variable {c : DSL.Context} {vs : List Nat} {rs : List Answer} {tr : Trace}
  {xs : List Action} {ys : List DSL.Expr} {ts : List DSL.Ty}

theorem read {f : DSL.Expr} {sig : DSL.Signature} {args : List DSL.Expr}
    {a n : Nat} {ns : List Nat}
    (addr : f.output .address {c with responses := vs} = some a)
    (ready : DSL.wireArgs {c with responses := vs} sig.inputs args = some ns)
    (fits : sig.output.fits n = true) :
    run c (live (.abi (.returned n) :: rs) tr vs) (Term.request f sig args :: xs) ts ys =
      run c (live rs (tr ++ [.call (.abi a 0 sig ns .abi .closed) (.abi (.returned n))])
        (vs ++ [n])) xs ts ys := by
  let init := live (.abi (.returned n) :: rs) tr vs
  have step : Execution.step c init (Term.request f sig args) =
      init.invoke c.static (.abi a 0 sig ns .abi .closed) := by
    change (do
      let some to := f.output .address {c with responses := vs} | return init.fail
      let some input := DSL.wireArgs {c with responses := vs} sig.inputs args | return init.fail
      init.invoke c.static (.abi to 0 sig input .abi .closed)) = _
    rw [addr,ready]
  rw [run_cons,step]
  simp [init,Execution.invoke,Invocation.amount,fits,live]

/-- Apply every checked bound, or stop at the first failing test.
    Neither branch consumes an additional external answer. -/
theorem limitCases {gs : List Bound} {a b : DSL.Expr} {x y : Nat} {i : EVM.Input}
    (left : Eval c vs a x) (right : Eval c vs b y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx))) :
    run c (live rs tr vs) (gs.map (fun g => Term.demand (g.test a b)) ++ xs) ts ys =
      if gs.all (·.holds i x y) then run c (live rs tr vs) xs ts ys else done rs tr [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have test := g.semantic left.now right.now (decoded g (List.mem_cons_self ..))
    rw [List.map_cons,List.cons_append,run_demand,ih (fun h mem => decoded h (List.mem_cons_of_mem _ mem))]
    simp only [test,List.all_cons,Bool.and_eq_true]
    split <;> simp_all

theorem limits {gs : List Bound} {a b : DSL.Expr} {x y : Nat} {i : EVM.Input}
    (left : Eval c vs a x) (right : Eval c vs b y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (passed : gs.all (·.holds i x y) = true) :
    run c (live rs tr vs) (gs.map (fun g => Term.demand (g.test a b)) ++ xs) ts ys =
      run c (live rs tr vs) xs ts ys := by
  rw [limitCases left right decoded,ite_eq_left passed]

end FormalEVM.IR.Auto.ServiceSourceSteps
