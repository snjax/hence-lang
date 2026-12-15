import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.DSL.Exchange.Liquidity.Run
import FormalEVM.DSL.Exchange.Liquidity.Settle

/-! Carry a checked list of ABI price tests and one actual ABI reply through
    arbitrary continuations of the service interpreter. -/
namespace FormalEVM.IR.Auto.ServiceLimits
open DSL DSL.Exchange.Full.Liquidity
open DSL.Service (Action Answer Execution)

variable {rs : List Answer} {tr : Trace} {xs : List Action} {ts : List Ty} {ys : List Expr}

theorem run_tests (gs : List Bound) {i : EVM.Input} {c : Context} {q x y : Nat} {a b : Expr}
    (left : a.eval {c with responses := [q]} = some x)
    (right : b.eval {c with responses := [q]} = some y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (holds : gs.all (·.holds i x y) = true) :
    run c (live rs tr [q]) (gs.map (fun g => Term.demand (g.test a b)) ++ xs) ts ys =
      run c (live rs tr [q]) xs ts ys := by
  have tests := (tests_iff gs left right decoded).mpr holds
  clear holds decoded
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.cons_append,run_demand,ite_eq_left (tests g (by simp))]
    exact ih fun h mem => tests h (List.mem_cons_of_mem _ mem)

/-- Only the response from this trace is consumed. No proof for hypothetical
    replies, alternative child exits, or a particular suffix is needed. -/
theorem run_ask_returned {c : Context} {vs : List Nat} {us : List Update}
    {target : Expr} {sig : Signature} {args : List Expr} {ns : List Nat} {address n : Nat}
    (addr : target.output .address {c with responses := vs} = some address)
    (ready : wireArgs {c with responses := vs} sig.inputs args = some ns)
    (fit : sig.output.fits n = true) :
    run c (live (.abi (.returned n) :: rs) tr vs us) (Term.request target sig args :: xs) ts ys =
      run c (live rs (tr ++ [.call (.abi address 0 sig ns .abi .closed) (.abi (.returned n))])
        (vs ++ [n]) us) xs ts ys := by
  rw [run_cons]
  let f := live (.abi (.returned n) :: rs) tr vs us
  have step : Execution.step c f (Term.request target sig args) =
      f.invoke c.static (.abi address 0 sig ns .abi .closed) := by
    change (do
      let some t := target.output .address {c with responses := vs} | return f.fail
      let some words := wireArgs {c with responses := vs} sig.inputs args | return f.fail
      f.invoke c.static (.abi t 0 sig words .abi .closed)) = _
    rw [addr,ready]
  rw [step]
  simp [f,Execution.invoke,Service.Invocation.amount,fit,live]

end FormalEVM.IR.Auto.ServiceLimits
