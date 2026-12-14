import FormalEVM.DSL.Exchange.Trade.Spec
import FormalEVM.DSL.Exchange.Liquidity.Branch
import FormalEVM.DSL.Pure

namespace FormalEVM.DSL.Exchange.Full.Trade
open Liquidity
open Service (Answer Execution Action)

variable {a : Ambient} {s : State} {c : Context} {rs : List Answer} {tr : Trace}
    {vs : List Nat} {xs : List Action} {ts : List Ty} {ys : List Expr}

theorem payThen {to eth : Expr} {addr wei : Nat} {k : List Answer → Trace → Verdict}
    (pre : Ambient.Clean s)
    (target : to.output .address {c with responses := vs} = some addr)
    (ready : eth.output .uint {c with responses := vs} = some wei)
    (next : ∀ data rest,
      let calls := tr ++ [Service.Effect.call (.send addr wei) (.send true data)]
      Matches a s (run c (live rest calls vs) xs ts ys) (k rest calls)) :
    Matches a s (run c (live rs tr vs) (.send to eth :: xs) ts ys)
      (pay s c.static rs tr addr wei k) := by
  rw [run_cons]
  let f := live rs tr vs
  let ctx := {c with responses := vs}
  have step : Execution.step c f (.send to eth) =
      f.invoke c.static (.send addr wei) := by
    change (do
      let some t := to.output .address ctx | return f.fail
      let some v := eth.output .uint ctx | return f.fail
      f.invoke c.static (.send t v)) = _
    unfold ctx
    rw [target,ready]
  rw [step]
  unfold f pay
  split
  · rename_i deny
    simp only [Execution.invoke,Service.Invocation.amount,deny,ite_true,Option.bind_some,
      pure,run_stopped]
    exact Matches.done pre _ _ _ _
  · rename_i allow
    simp only [Execution.invoke,Service.Invocation.amount,ite_eq_right allow]
    cases rs with
    | nil => exact Matches.absent
    | cons r rest =>
      cases r with
      | abi => exact Matches.absent
      | send ok data =>
        cases ok
        · let calls := tr ++ [Service.Effect.call (.send addr wei) (.send false data)]
          suffices Matches a s
              (run c ((live rest calls vs).fail .empty) xs ts ys) (stop s rest calls) from this
          rw [run_stopped]
          exact Matches.done pre _ _ _ _
        · exact next data rest

theorem conditionalSend {eth : Expr} {wei : Nat}
    (ready : eth.eval {c with responses := vs} = some wei) :
    run c (live rs tr vs) (.send .sender eth [(.lit 0 : Expr).lt eth] :: xs) ts ys =
    if 0 < wei then run c (live rs tr vs) (.send .sender eth :: xs) ts ys
    else run c (live rs tr vs) xs ts ys := by
  rw [run_cons,run_cons]
  let f := live rs tr vs
  let ctx := {c with responses := vs}
  have step : Execution.step c f (.send .sender eth [(.lit 0 : Expr).lt eth]) =
      if 0 < wei then Execution.step c f (.send .sender eth) else some f := by
    change (do
      let some active := enabled ctx [(.lit 0 : Expr).lt eth] | return f.fail
      unless active do return f
      let some t := Expr.sender.output .address ctx | return f.fail
      let some v := eth.output .uint ctx | return f.fail
      f.invoke c.static (.send t v)) = _
    unfold ctx
    by_cases h : 0 < wei <;> simp [enabled,Expr.eval,ready,h] <;> rfl
  rw [step]
  split <;> rfl

theorem logStatic {event : String} {args : List Expr} {inputs : List Ty} (st : c.static = true) :
    run c (live rs tr vs) (Term.event event inputs args :: xs) ts ys =
      done rs tr [] .staticViolation := by
  rw [run_cons]
  have step : Execution.step c (live rs tr vs) (Term.event event inputs args) =
      some ((live rs tr vs).fail .staticViolation) := by
    simp [Execution.step,Term.event,Term.act,live,Frame.step,enabled,Frame.apply,
      st,Execution.fail,Frame.fail]
  rw [step]
  exact run_stopped ..

theorem acceptThen {event : String} {inputs : List Ty} {args : List Expr}
    {caller sold bought : Nat} {ns : List Nat}
    (ok : a.Valid) (pre : Ambient.Clean s) (h : Valid s)
    (ready : wireArgs {c with responses := vs} inputs args = some [caller,sold,bought])
    (values : wireArgs {c with responses := vs} ts ys = some ns) :
    Matches a s (run c (live rs tr vs) [Term.event event inputs args] ts ys)
      (accept s c.static rs tr event caller sold bought ns) := by
  unfold accept
  split
  · rw [logStatic ‹_›]
    exact Matches.done pre _ _ _ _
  · rw [run_log (Bool.eq_false_iff.mpr ‹_›) ready,run_nil]
    cases rs with
    | cons => exact Matches.absent
    | nil =>
      simp [Execution.close,live,underfunded,values]
      apply Matches.success
      intro t
      rw [Equations.nil_iff]
      constructor
      · rintro ⟨clean,rfl',_⟩
        exact ((Ambient.inject_eq pre clean).mp rfl'.symm).symm
      · rintro rfl
        exact ⟨pre,rfl,(h.inject ok).pre⟩

end FormalEVM.DSL.Exchange.Full.Trade
