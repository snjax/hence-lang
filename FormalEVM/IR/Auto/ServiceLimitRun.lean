import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.DSL.Exchange.Liquidity.Branch
import FormalEVM.IR.Auto.ServiceGuardPrefix

/-! Carry a checked list of ABI price tests and one actual ABI reply through
    arbitrary continuations of the service interpreter. -/
namespace FormalEVM.IR.Auto.ServiceLimits
open DSL DSL.Exchange.Full.Liquidity
open DSL.Service (Action Answer Execution)

variable {rs : List Answer} {tr : Trace} {xs : List Action} {ts : List Ty} {ys : List Expr}

/-- Evaluate the entire list, including failures and an arbitrary continuation.
    Every generated price schedule uses this same correspondence. -/
theorem run_tests_eq (gs : List Bound) {i : EVM.Input} {c : Context} {q x y : Nat} {a b : Expr}
    (left : a.eval {c with responses := [q]} = some x)
    (right : b.eval {c with responses := [q]} = some y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx))) :
    run c (live rs tr [q]) (gs.map (fun g => Term.demand (g.test a b)) ++ xs) ts ys =
      if gs.all (·.holds i x y) then run c (live rs tr [q]) xs ts ys else done rs tr [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.cons_append,run_demand,
      ih (fun h mem => decoded h (List.mem_cons_of_mem _ mem))]
    simp only [List.all_cons,Bool.and_eq_true,ite_and,g.semantic left right (decoded g (by simp))]

theorem run_tests (gs : List Bound) {i : EVM.Input} {c : Context} {q x y : Nat} {a b : Expr}
    (left : a.eval {c with responses := [q]} = some x)
    (right : b.eval {c with responses := [q]} = some y)
    (decoded : ∀ g ∈ gs, c.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (holds : gs.all (·.holds i x y) = true) :
    run c (live rs tr [q]) (gs.map (fun g => Term.demand (g.test a b)) ++ xs) ts ys =
      run c (live rs tr [q]) xs ts ys := by
  rw [run_tests_eq gs left right decoded,ite_eq_left holds]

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

/-- Lift the result of an entry to its actual service program. Validity
    rules out a base method shadowing the selected service entry. -/
theorem entry_admits_iff {p : Service.Program} {name : String} {e : Service.Entry}
    {a : Ambient} {s t : State} {caller : Nat} {args : List Nat} {static : Bool}
    {verdict : Verdict} {o : Service.Outcome} (base : p.base.contract = DSL.Exchange.contract)
    (valid : p.valid = true) (found : p.method name = some e)
    (ok : a.Valid) (pre : Ambient.Clean s) (h : DSL.Exchange.Valid s)
    (sender : caller < 2^160)
    (exactly : Matches a s (e.execute a.value (frame a s caller args static) rs) verdict)
    : p.admits (.named name) a {sender := caller,args,read := s,static} rs o t ↔
      verdict = some (o,t) := by
  have shadow : p.base.contract.method name = none := by
    unfold Service.Program.method at found
    have selected := List.find?_some found
    have label : e.name = name := eq_of_beq selected
    rw [← label]
    exact (ServiceGuardPrefix.selectEntry valid (List.mem_of_find?_eq_some found)).1
  have addr : Ty.address.fits caller = true := decide_eq_true sender
  rw [← exactly o t,Service.Program.admits,Service.Program.execute,shadow,found]
  simp only [base,frame,
    valid,ok,pre,addr,(h.inject ok).pre,true_and]

theorem entry_admits {p : Service.Program} {name : String} {e : Service.Entry}
    {a : Ambient} {s t : State} {caller : Nat} {args : List Nat} {static : Bool}
    {verdict : Verdict} {o : Service.Outcome} (base : p.base.contract = DSL.Exchange.contract)
    (valid : p.valid = true) (found : p.method name = some e)
    (ok : a.Valid) (pre : Ambient.Clean s) (h : DSL.Exchange.Valid s)
    (sender : caller < 2^160)
    (exactly : Matches a s (e.execute a.value (frame a s caller args static) rs) verdict)
    (result : verdict = some (o,t)) :
    p.admits (.named name) a {sender := caller,args,read := s,static} rs o t := by
  exact (entry_admits_iff base valid found ok pre h sender exactly).mpr result

end FormalEVM.IR.Auto.ServiceLimits
