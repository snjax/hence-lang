import FormalEVM.IR.Auto.ServiceRouteResolution

/-! Recover the actual routed entry and its call arguments from the checked
    service. In particular the method name comes from the source, not from
    the conventional name for the order. -/
namespace FormalEVM.IR.Auto.ServiceRouteSource
open EVM (Bytes)
open World.Execution (Snapshot)
open ServiceReplay
open DSL.Service DSL.Exchange DSL.Exchange.Full
open ServiceRoutes (Hop Test Sites Settlements)

variable {raw : List Nat} {deps : Imports} {code : Bytes} {q : Bucket.Plan}
  {ts : Targets} {receiver find query collect gas : Nat} {hs : List Header} {rs : List Decoder}
  {hops : List Hop} {sites : Sites} {settlements : Settlements}
  {r : Hop} {d : Snapshot} {p : Program} {e : Entry} {front : List Action}

def order (r : Hop) (d : Snapshot) : Route.Order :=
  {r.order with
    amount := arg d 0, limit := arg d 1, etherLimit := arg d 2,
    deadline := arg d 3, recipient := if r.transfer then some (arg d 4) else none,
    address := r.target d}

def peer (r : Hop) : DSL.Expr :=
  if r.lookup then .response 0 else Route.Build.last r.order

def request (r : Hop) : Action :=
  Liquidity.Term.request (.scalar "factory") Liquidity.registry [Route.Build.last r.order]

def result (r : Hop) : DSL.Expr := Route.Build.value r.exact (Route.Build.count r.order)

/-- The split is at the first pricing call. Total local checks are allowed
    anywhere, but checking the factory's reply requires a preceding request. -/
structure Shape (p : Program) (r : Hop) (e : Entry) (front : List Action) : Prop where
  member : e ∈ p.methods
  base : p.base.contract.method r.reader.name = none
  selected : p.method r.reader.name = some e
  name : e.name = r.reader.name
  types : e.inputs = Route.Build.types r.order
  abi : e.inputs = r.reader.types
  outputs : e.outputs = [.uint]
  payable : e.payable = false
  body : e.body = .finish (front ++ r.suffix (peer r)) [result r]
  guards : ∃ rest : List Action,
    front.filter (fun a => !(totalCheck e.inputs.length a)) =
      r.reader.guards.map Guard.demand ++ (if r.lookup then [request r] else []) ++ rest ∧
    rest.filter (fun a => !(r.lookup && a == Liquidity.Term.check (.response 0))) =
      r.shared.map (Test.demand (peer r))

private theorem cut {α} (xs : List α) (f : α → Bool) :
    xs.takeWhile f ++ xs.drop (xs.takeWhile f).length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : f x <;> simp [h,ih]

private theorem selectEntry (ok : p.valid = true) (mem : e ∈ p.methods) :
    p.base.contract.method e.name = none ∧ p.method e.name = some e := by
  simp only [Program.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,uniq,apart⟩ := List.nodup_append.mp ok.1.1.2
  constructor
  · apply List.find?_eq_none.mpr
    intro x member eq
    exact apart x.name (List.mem_map_of_mem member) _ (List.mem_map_of_mem mem) (eq_of_beq eq)
  · unfold Program.method
    cases eq : p.methods.find? (·.name == e.name) with
    | none => exact False.elim (List.find?_eq_none.mp eq e mem (by simp))
    | some y =>
      have test := List.find?_some eq
      have same := eq_of_beq test
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some eq)
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
      have ii : i < (p.methods.map Entry.name).length := by simpa
      have kk : k < (p.methods.map Entry.name).length := by simpa
      have : i = k := (uniq.getElem_inj (hi := ii) (hj := kk)).mp (by simpa)
      subst k
      rfl

theorem shape (ok : p.valid = true) (mem : e ∈ p.methods)
    (linked : r.matchesEntry e = true) : ∃ front, Shape p r e front := by
  unfold Hop.matchesEntry at linked
  simp only [Id.run,pure] at linked
  split at linked <;> try contradiction
  rename_i xs vals body
  obtain ⟨name,types,abi,out,pay,ret,early,late,tail⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp linked).1
  obtain ⟨base,selected⟩ := selectEntry ok mem
  rw [name] at base selected
  let f := fun a : Action => match a with
    | .rule ⟨_, .call _⟩ _ => a == request r
    | _ => true
  refine ⟨xs.takeWhile f,mem,base,selected,name,types,abi,out,pay,?_,_,?_,late⟩
  · change xs.drop (xs.takeWhile f).length = r.suffix (peer r) at tail
    rw [body,ret,← tail,cut]
    rfl
  · exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ _) early)

def ambient (d : Snapshot) : DSL.Ambient := ⟨d.owner,d.balance,d.time,d.input.value⟩

def context (r : Hop) (d : Snapshot) (s : DSL.State) (static : Bool) : DSL.Context :=
  {sender := d.caller, args := (order r d).args, read := s, static}

def replies (r : Hop) (x : Nat) := if r.lookup then [x] else []

structure Arguments (p : Program) (r : Hop) (d : Snapshot) : Prop where
  resolved : ServiceRoute.route p d.input = (.named r.reader.name,(order r d).args)
  valid : (order r d).Valid
  fits : ServiceReplay.fits r.endpoint.types d.input
  free : d.input.value = 0
  sender : d.caller < 2^160
  guards : passes d r.reader.guards
  recipient : (order r d).recipient.getD d.caller = r.recipient d

private theorem words (r : Hop) (d : Snapshot) :
    (order r d).args = ServiceRoute.values d.input.data 4 r.endpoint.types.length := by
  cases t : r.transfer <;> simp [order,Route.Order.args,Hop.target,Hop.endpoint,
    Route.Build.entry,Route.Build.types,Hop.order,t] <;> rfl

/-- The expressions used by the generated suffix in its actual DSL evaluation
    context. Later answers cannot change the selected destination or peer. -/
theorem Arguments.operands (a : Arguments p r d) (s : DSL.State) (static : Bool)
    (x : Nat) (direct : r.lookup = false → x = r.target d) (later : List Nat) :
    let c := {context r d ((ambient d).inject s) static with responses := replies r x ++ later}
    (Route.Build.destination r.order).eval c = some (r.recipient d) ∧
    (Route.Build.last r.order).eval c = some (r.target d) ∧
    (peer r).eval c = some x ∧ Route.Build.count r.order = (replies r x).length ∧
    r.recipient d < 2^160 ∧ r.target d < 2^160 := by
  have width : r.recipient d < 2^160 := by
    rw [← a.recipient]
    cases h : (order r d).recipient with
    | some n => exact a.valid.recipient n h
    | none => exact a.sender
  refine ⟨?_,?_,?_,?_,width,a.valid.address⟩
  all_goals
    cases t : r.transfer <;> cases l : r.lookup <;>
      simp [context,order,Hop.order,Hop.target,Hop.recipient,peer,replies,t,l,
        Route.Build.destination,Trade.Build.buyer,Route.Order.args,Route.Build.last,
        Route.Build.count,DSL.Expr.eval] at direct ⊢ <;> exact direct.symm

theorem Arguments.agree (a : Arguments p r d) (entry : Shape p r e front)
    (s : DSL.State) (static : Bool) (answers : List Answer) :
    p.execute (.named r.reader.name) (ambient d) (context r d s static) answers =
      (Body.finish (front ++ r.suffix (peer r)) [result r]).run [.uint]
        (context r d ((ambient d).inject s) static) {pending := answers} := by
  have len : e.inputs.length = (order r d).args.length := by
    rw [entry.types]
    cases t : r.transfer <;> simp [Route.Build.types,order,Route.Order.args,Hop.order,t]
  have clean := a.fits
  unfold ServiceReplay.fits at clean
  rw [← words] at clean
  change ((Route.Build.types r.order |>.zip (order r d).args).all fun (t,n) => t.fits n) = true at clean
  rw [← entry.types] at clean
  simp [Program.execute,entry.base,entry.selected,Entry.execute,entry.body,entry.outputs,
    ambient,context,a.free,len,clean]

private theorem recipientWidth (transfer : Bool) (to caller : Nat)
    (ok : (if transfer then to else caller) < 2^160) :
    ∀ x ∈ (if transfer then some to else none), x < 2^160 := by
  cases transfer <;> simp_all

private theorem recipientValue (transfer : Bool) (to caller : Nat) :
    (if transfer then some to else none).getD caller = if transfer then to else caller := by
  cases transfer <;> rfl

structure Certificate (raw : List Nat) (deps : Imports) (code : Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites) (query collect : Nat)
    (settlements : Settlements) (gas : Nat) : Prop extends
    ServiceRoutes.Resolution raw deps code q ts receiver hs rs hops find sites query collect settlements gas where
  entries : ∀ {p}, Translation raw deps p → ∀ r ∈ hops,
    ∃ e front, Shape p r e front ∧ ∀ {h : Header} {d : Snapshot},
      Region.sig d.input = ServiceRoute.tag r.endpoint → h.matchesSource p ts r.endpoint = true →
      h.accepts d = true → d.caller < 2^160 → r.valid d → Arguments p r d

theorem _root_.FormalEVM.IR.Auto.ServiceRoutes.Resolution.source
    (c : ServiceRoutes.Resolution raw deps code q ts receiver hs rs hops find sites query collect settlements gas) :
    Certificate raw deps code q ts receiver hs rs hops find sites query collect settlements gas := by
  refine ⟨c,?_⟩
  intro p src r mem
  have routes := c.routes.parsed
  unfold ServiceRoutes.linked at routes
  rw [translated src] at routes
  obtain ⟨matched,_⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 r mem)
  obtain ⟨e,member,checks⟩ := List.any_eq_true.mp matched
  obtain ⟨s,proof,valid,_,_,_,link⟩ := c.routes.decoded.admission.router.elaborated
  cases Translation.unique src proof
  obtain ⟨front,entry⟩ := shape valid member checks
  refine ⟨e,front,entry,?_⟩
  intro h d hit header accepted caller ok
  have present : r.endpoint ∈ p.endpoints := by
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,member,by
      simp [Hop.endpoint,Entry.canonical,Route.Build.entry,entry.name,entry.types]⟩)
  have pay : p.payable r.reader.name = false := by
    simp [Program.payable,entry.base,entry.selected,entry.payable]
  obtain ⟨_,_,width,closed⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp header).1
  change h.payable = p.payable r.reader.name at closed
  obtain ⟨len,free⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
  rw [width] at len
  simp [closed,pay] at free
  have types : r.endpoint.types = r.reader.types := entry.types.symm.trans entry.abi
  have clean : fits r.endpoint.types d.input := by rw [types]; exact ok.1
  have long := Nat.le_trans (Nat.le_add_right _ _) len
  have tags := GatedService.distinct c.routes.decoded.admission.router.checked link
  have addr := c.routes.addresses src mem d caller ok
  have resolution := (ServiceRoute.named_iff (i:=d.input) (args:=(order r d).args)
    valid tags present).mpr ⟨long,hit,(ServiceRoute.decode_iff long).mpr ⟨len,clean,words r d⟩⟩
  have word (i : Nat) : arg d i < 2^256 := full (d.input.data.drop (4+32*i))
  refine ⟨resolution,⟨word 0,word 1,word 2,word 3,?_,?_⟩,clean,free,caller,ok.2,?_⟩
  · have to := (ServiceRoutes.address (r.recipient d)).isLt
    rw [addr.2] at to
    exact recipientWidth r.transfer (arg d 4) d.caller to
  · have target := (ServiceRoutes.address (r.target d)).isLt
    rw [addr.1] at target
    exact target
  · exact recipientValue r.transfer (arg d 4) d.caller

end FormalEVM.IR.Auto.ServiceRouteSource
