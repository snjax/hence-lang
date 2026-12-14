import FormalEVM.DSL.Exchange.Route.Terms
import FormalEVM.DSL.Exchange.Trade.Settle

namespace FormalEVM.DSL.Exchange.Full.Route
open Service (Answer Action Execution)
open Liquidity
open Trade (Eval)

variable {a : Ambient} {s : State} {c : Context} {rs : List Answer} {tr : Trace}
  {vs : List Nat} {xs : List Action} {ts : List Ty} {ys : List Expr}

/-- The returned word can be read only in the continuation reached after
    this call, and it is still available after further external effects. -/
theorem newest (c : Context) (vs : List Nat) (n : Nat) :
    Eval c (vs ++ [n]) (.response vs.length) n := by
  intro tail
  simp [Expr.eval]

theorem accepted {n : Nat} {yes : Verdict} (pre : Ambient.Clean s)
    (next : n = 1 → Matches a s (run c (live rs tr (vs ++ [n])) xs ts ys) yes) :
    Matches a s (run c (live rs tr (vs ++ [n]))
      (Term.demand (.response vs.length) :: xs) ts ys) (if n = 1 then yes else stop s rs tr) := by
  rw [run_demand,(newest c vs n).now]
  simp only [Option.some.injEq]
  split
  · exact next ‹_›
  · exact Matches.done pre _ _ _ _

theorem paid {peer eth : Expr} {sig : Signature} {args : List Expr} {ns : List Nat}
    {addr wei : Nat} {k : Nat → List Answer → Trace → Verdict}
    (pre : Ambient.Clean s)
    (target : peer.output .address {c with responses := vs} = some addr)
    (ready : wireArgs {c with responses := vs} sig.inputs args = some ns)
    (amount : eth.output .uint {c with responses := vs} = some wei)
    (next : ∀ n rest, sig.output.fits n = true →
      let calls := tr ++ [Service.Effect.call (.abi addr wei sig ns .abi .closed)
        (.abi (.returned n))]
      Matches a s (run c (live rest calls (vs ++ [n])) xs ts ys) (k n rest calls)) :
    Matches a s (run c (live rs tr vs) (Build.paid peer sig args eth :: xs) ts ys)
      (payABI s c.static rs tr addr wei sig ns k) := by
  rw [run_cons]
  let f := live rs tr vs
  let ctx := {c with responses := vs}
  have step : Execution.step c f (Build.paid peer sig args eth) =
      f.invoke c.static (.abi addr wei sig ns .abi .closed) := by
    change (do
      let some t := peer.output .address ctx | return f.fail
      let some vs := wireArgs ctx sig.inputs args | return f.fail
      let some value := eth.output .uint ctx | return f.fail
      f.invoke c.static (.abi t value sig vs .abi .closed)) = _
    unfold ctx
    rw [target,ready,amount]
  rw [step]
  unfold f payABI
  split
  · rename_i deny
    simp only [Execution.invoke,Service.Invocation.amount,deny,ite_true,Option.bind_some,pure,run_stopped]
    exact Matches.done pre _ _ _ _
  · rename_i allow
    simp only [Execution.invoke,Service.Invocation.amount,ite_eq_right allow]
    cases rs with
    | nil => exact Matches.absent
    | cons r rest =>
      cases r with
      | send => exact Matches.absent
      | abi r =>
        let calls := tr ++ [Service.Effect.call (.abi addr wei sig ns .abi .closed) (.abi r)]
        have failed : Matches a s
            (run c ((live rest calls vs).fail .empty) xs ts ys) (stop s rest calls) := by
          rw [run_stopped]
          exact Matches.done pre _ _ _ _
        cases r with
        | reverted => exact failed
        | malformed => exact failed
        | returned n =>
          by_cases fit : sig.output.fits n = true
          · simp [live,fit]
            exact next n rest fit
          · simp [live,fit]
            exact failed

end FormalEVM.DSL.Exchange.Full.Route
