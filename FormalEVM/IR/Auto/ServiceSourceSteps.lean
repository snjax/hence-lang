import FormalEVM.IR.Auto.ServiceGuardPrefix
import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.DSL.Exchange.Trade.Price

/-! Generic source reduction for a known successful reply and a variable
    list of price bounds. A reply advances the response index exactly once.
    Passing the bounds does not consume answers or modify the trace. -/
namespace FormalEVM.IR.Auto.ServiceSourceSteps
open DSL.Service DSL.Exchange.Full DSL.Exchange.Full.Liquidity
open Trade (Eval)
open ServiceGuardPrefix (Skip skipDemand skipAll)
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

theorem limits {gs : List Bound} {a b : DSL.Expr} {x y : Nat} {i : EVM.Input}
    (left : Eval c vs a x) (right : Eval c vs b y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (passed : gs.all (·.holds i x y) = true) :
    run c (live rs tr vs) (gs.map (fun g => Term.demand (g.test a b)) ++ xs) ts ys =
      run c (live rs tr vs) xs ts ys := by
  apply skipAll
  intro act member
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp member
  exact skipDemand (((ServiceLimits.tests_iff gs left.now right.now decoded).mpr passed) g mem)

end FormalEVM.IR.Auto.ServiceSourceSteps
