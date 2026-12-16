import FormalEVM.IR.Auto.ServiceTradeEntry
import FormalEVM.DSL.Exchange.Trade.Entry

/-! Reduce a named direct trade from the parsed service to the pricing and
    settlement engine. Only the guards actually present in the source are
    required. No assumptions on the availability or validity of replies. -/
namespace FormalEVM.IR.Auto.ServiceTradeSource
open DSL.Service DSL.Exchange.Full DSL.Exchange.Full.Liquidity
open ServiceReplay ServiceTradeEntry
open ServiceTrades (Route)
open World.Execution (Snapshot)

variable {p : Program} {r : Route} {d : Snapshot} {e : Entry}

private theorem dropCheck (x : DSL.Expr) (xs : List Action) :
    (Term.check x :: xs).dropWhile (· != Term.readReserve) =
      xs.dropWhile (· != Term.readReserve) := by rfl

private theorem dropDemand (x : DSL.Expr) (xs : List Action) :
    (Term.demand x :: xs).dropWhile (· != Term.readReserve) =
      xs.dropWhile (· != Term.readReserve) := by rfl

private theorem dropReserve (xs : List Action) :
    (Term.readReserve :: xs).dropWhile (· != Term.readReserve) = Term.readReserve :: xs := by rfl

/-- The template's numerical arguments are placeholders. The frame and
    the actual order both use the words decoded from this request. -/
private theorem start (r : Route) (d : Snapshot) (s : DSL.State) (static : Bool)
    (rs : List Answer) :
    run (frame (ambient d) s d.caller (order (some r) d).args static) (live rs)
      ((Trade.Build.actions r.order r.strict).dropWhile (· != Term.readReserve))
      (Trade.Build.outputs r.order) (Trade.Build.values r.order) =
    Trade.Build.start (order (some r) d) (ambient d) s d.caller static rs r.strict := by
  cases r with
  | mk _ ether exact transfer =>
    cases ether <;> cases exact <;> cases transfer <;>
      simp only [Route.order,Bool.false_eq_true,↓reduceIte,Trade.Build.actions,
        Trade.Build.allowed,Option.isSome,Trade.Build.ether,Trade.Build.token,
        dropCheck,dropDemand,dropReserve,Trade.Build.start,Trade.Build.outputs,Trade.Build.values,
        order,Trade.Order.trade,Trade.Build.quantity,Trade.Build.bound,Trade.Build.destination,
        Trade.Build.buyer,beq_iff_eq,reduceCtorEq]

theorem body (matched : r.matchesEntry e = true) (accepted : accepted (some r) d) :
    r.name = e.name ∧ e.inputs = r.endpoint.types ∧ e.payable = r.ether ∧
    ∀ s static rs, e.body.run e.outputs
      (frame (ambient d) s d.caller (order (some r) d).args static) {pending := rs} =
    Trade.Build.start (order (some r) d) (ambient d) s d.caller static rs r.strict := by
  unfold Route.matchesEntry at matched
  simp only [Id.run,pure,Trade.Build.entry] at matched
  split at matched <;> try contradiction
  rename_i xs ys acts
  obtain ⟨name,types,out,pay,result,_,tail,checks,bounds⟩ := of_decide_eq_true matched
  refine ⟨name,types,?_,?_⟩
  · rw [pay]
    cases dir : r.ether <;> simp [Route.order,dir,Trade.Order.payable]
  intro s static rs
  let c := frame (ambient d) s d.caller (order (some r) d).args static
  have words : (order (some r) d).args = ServiceRoute.values d.input.data 4 e.inputs.length := by
    rw [types]
    exact ServiceTradeEntry.words r d
  let test := fun a => a != Term.readReserve
  have skip : ∀ a ∈ xs.takeWhile test, ServiceGuardPrefix.Skip c [] a := by
    apply ServiceGuardPrefix.erase (n := e.inputs.length)
    · change (order (some r) d).args.length = _
      rw [words,ServiceRoute.values_length]
    · rw [checks]
      exact ServiceGuardPrefix.earlySkip words bounds accepted.2.2.2
  rw [acts,out,result,← start]
  change run c (live rs) xs _ _ = _
  rw [← ServiceGuardPrefix.cut xs test,ServiceGuardPrefix.skipAll skip]
  exact PrefixEquiv.finish tail _ _ c (live rs)

/-- The selected service method has no base-method shadow, and the admitted
    request supplies both the payment and clean ABI arguments it requires. -/
theorem execute (valid : p.valid = true) (member : e ∈ p.methods)
    (matched : r.matchesEntry e = true) (ok : accepted (some r) d)
    (s : DSL.State) (static : Bool) (rs : List Answer) :
    p.execute (.named r.name) (ambient d)
      {sender := d.caller, args := (order (some r) d).args, read := s, static} rs =
    Trade.Build.start (order (some r) d) (ambient d) s d.caller static rs r.strict := by
  obtain ⟨base,selected⟩ := ServiceGuardPrefix.selectEntry valid member
  obtain ⟨name,types,pay,suffix⟩ := body matched ok
  obtain ⟨_,clean,args⟩ := (ServiceRoute.decode_iff
    (Nat.le_trans (Nat.le_add_right _ _) ok.1)).mp (ServiceTradeEntry.decode ok).1
  have len : e.inputs.length = (order (some r) d).args.length := by
    rw [types,args,ServiceRoute.values_length]
  rw [←args,←types] at clean
  have accepts : (d.input.value == 0 || e.payable) = true := by
    simp [pay,or_comm,ok.2.1]
  rw [name,← suffix]
  simp [Program.execute,base,selected,Entry.execute,frame,ambient,len,clean,accepts]

structure Pricing (raw : List Nat) (deps : Imports) (code : EVM.Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Route)
    (query : Nat) (locks : ServiceReserve.Sites) : Prop extends
    toEntry : Certificate raw deps code q ts receiver hs rs query locks where
  reduction : ∀ {p}, Translation raw deps p → ∀ r ∈ rs, ∀ {d}, accepted (some r) d →
    ∀ s static answers,
    p.execute (.named r.name) (ambient d)
      {sender := d.caller, args := (order (some r) d).args, read := s, static} answers =
    Trade.Build.start (order (some r) d) (ambient d) s d.caller static answers r.strict

theorem _root_.FormalEVM.IR.Auto.ServiceTradeEntry.Certificate.pricing
    {raw deps code q ts receiver hs rs query locks}
    (cert : Certificate raw deps code q ts receiver hs rs query locks) :
    Pricing raw deps code q ts receiver hs rs query locks := by
  refine ⟨cert,?_⟩
  intro p src r mem d ok
  have routes := cert.parsed
  unfold ServiceTrades.linked at routes
  rw [translated src] at routes
  obtain ⟨e,member,matched⟩ := List.any_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem)).1
  obtain ⟨_,proof,valid,_⟩ := cert.admitted.router.elaborated
  cases Translation.unique src proof
  exact execute valid member matched ok

end FormalEVM.IR.Auto.ServiceTradeSource
