import FormalEVM.IR.Auto.ServiceRouteExecution
import FormalEVM.IR.Auto.ServiceRouteResult
import FormalEVM.IR.Auto.ServicePriceStep
import FormalEVM.DSL.Exchange.Route.Forward

/-! Replay the pricing suffix against a fixed list of observed answers.
    The layout, selectors, method names, limits and optional factory call
    are supplied by the compiler certificate. -/
namespace FormalEVM.IR.Auto.ServiceRouteModel
open DSL.Service DSL.Exchange DSL.Exchange.Full DSL.Exchange.Full.Liquidity
open ServiceLimits (Bound)
open Trade (Eval)
open World (Address)
open World.Execution (Process Snapshot snapshot)
open ServiceRoutes (Hop)
open ServiceReplay (arg)
open ServiceRouteSource (ambient entry order context replies)
set_option maxRecDepth 15000
set_option maxHeartbeats 480000

variable {a : DSL.Ambient} {s : DSL.State} {caller peer x n r : Nat}
  {ord : Route.Order} {vs : List Nat} {dest qty : DSL.Expr}
  {rs : List Answer} {tr : Trace} {gs : List Bound} {i : EVM.Input}

def priced (e : Exact) (j : Nat) (target to quote : DSL.Expr) (bounds : List Bound) : List Action :=
  let px := Route.Build.price e j quote
  let (sold,eth,tokens) := if e == .output then (px,quote,DSL.Expr.arg 0)
    else (DSL.Expr.arg 0,px,DSL.Expr.arg 1)
  Term.readReserve :: Trade.Build.arithmetic e (.response j) Term.cash quote
    (bounds.map (fun (g : Bound) => Term.demand (g.test px quote)) ++
      Route.Build.forward e (j+1) target to sold eth tokens)

def paid (a : DSL.Ambient) (s : DSL.State) (caller peer : Nat) (ord : Route.Order)
    (x n : Nat) :=
  let sold := if ord.exact == .input then ord.amount else x
  let tokens := if ord.exact == .input then ord.limit else ord.amount
  Route.forward a s caller peer ord.exact sold (ServiceRouteSettlement.value ord.exact x n)
    tokens ord.deadline (ord.recipient.getD caller) false

theorem advance (h : Route.Ready a s caller ord false vs dest peer)
    (decoded : ∀ g ∈ gs, ord.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (accepted : gs.all (·.holds i x n) = true) (nf : n < 2^256) (rf : r < 2^256)
    (hn : Eval (Route.ctx a s caller ord false) vs qty n)
    (value : price ord.exact r a.balance n = .success x) :
    Matches a s (run (Route.ctx a s caller ord false) (live (.abi (.returned r) :: rs) tr vs)
      (priced ord.exact vs.length dest (Route.Build.destination ord) qty gs)
      [.uint] [Route.Build.priceOut ord.exact vs.length qty])
      (paid a s caller peer ord x n rs
        (tr ++ [.call (.abi (token s) 0 Liquidity.balanceOf [a.self] .abi .closed) (.abi (.returned r))])) := by
  have cash : Eval (Route.ctx a s caller ord false) (vs ++ [r]) Term.cash a.balance := by
    intro tail
    simp [Term.cash,DSL.Expr.eval,Route.ctx,frame,DSL.Ambient.inject]
  obtain ⟨fit,hx,skip⟩ := ServicePriceStep.advance ord.exact (Route.newest _ vs r) cash (hn.append [r]) value
  have ready : DSL.wireArgs {Route.ctx a s caller ord false with responses := vs}
      Liquidity.balanceOf.inputs [Term.who] = some [a.self] := by
    simp [Liquidity.balanceOf,Term.who,DSL.wireArgs,DSL.Expr.output,DSL.Expr.eval,Route.ctx,frame,
      DSL.Ambient.inject,DSL.Ty.fits,h.ok.address]
  unfold priced Term.readReserve
  dsimp only
  rw [ServiceSourceSteps.read (sig := Liquidity.balanceOf) (Trade.tokenAddress h.state)
    ready (decide_eq_true rf),skip,Route.Build.price,ServiceSourceSteps.limits hx (hn.append [r]) decoded accepted]
  have qty₀ : Eval (Route.ctx a s caller ord false) (vs ++ [r]) (.arg 0) ord.amount := fun _ => rfl
  have tokens : Eval (Route.ctx a s caller ord false) (vs ++ [r]) (.arg 1) ord.limit := fun _ => rfl
  have count : vs.length + 1 = (vs ++ [r]).length := by simp
  unfold Route.Build.priceOut
  rw [count]
  obtain ⟨_,e,amt,_,_,_,_,_⟩ := ord
  cases e
  · exact Route.forwardBlock (h.more r) h.valid.amount fit h.valid.limit qty₀ hx tokens
  · exact Route.forwardBlock (h.more r) fit nf h.valid.amount hx (hn.append [r]) qty₀


def resolved (e : Exact) (j : Nat) (target to : DSL.Expr) (bounds : List Bound) :=
  match e with
  | .input => priced e j target to (.arg 0) bounds
  | .output => Term.request target Route.peerPrice [.arg 0] ::
      priced e (j+1) target to (.response j) bounds

def calls (a : DSL.Ambient) (s : DSL.State) (peer : Nat) (ord : Route.Order) (n r : Nat) : Trace :=
  let reserve := Effect.call (.abi (token s) 0 Liquidity.balanceOf [a.self] .abi .closed) (.abi (.returned r))
  match ord.exact with
  | .input => [reserve]
  | .output => [.call (.abi peer 0 Route.peerPrice [ord.amount] .abi .closed) (.abi (.returned n)),reserve]

theorem reduce (h : Route.Ready a s caller ord false vs dest peer)
    (decoded : ∀ g ∈ gs, ord.args[g.idx]? = some (Token.arg i (4+32*g.idx)))
    (accepted : gs.all (·.holds i x n) = true) (nf : n < 2^256) (rf : r < 2^256)
    (amount : ord.exact = .input → n = ord.amount)
    (value : price ord.exact r a.balance n = .success x) :
    Matches a s (run (Route.ctx a s caller ord false)
      (live (ServiceRoutePrice.answers ord.exact n r ++ rs) tr vs)
      (resolved ord.exact vs.length dest (Route.Build.destination ord) gs)
      [.uint] [Route.Build.value ord.exact vs.length])
      (paid a s caller peer ord x n rs (tr ++ calls a s peer ord n r)) := by
  obtain ⟨_,e,amt,_,_,_,_,_⟩ := ord
  cases e
  · exact advance h decoded accepted nf rf (qty := .arg 0) (fun _ => congrArg some (amount rfl).symm) value
  · simp only [resolved,Route.Build.value,ServiceRoutePrice.answers,List.cons_append,List.nil_append]
    have fit := h.valid.amount
    rw [ServiceSourceSteps.read (sig := Route.peerPrice)
      (h.address.output (decide_eq_true h.peerFit) (by decide)) (ns := [amt])
      (by simp [Route.peerPrice,DSL.wireArgs,DSL.Expr.output,DSL.Expr.eval,Route.ctx,frame,
        Route.Order.args,DSL.Ty.fits,fit]) (decide_eq_true nf)]
    have count : vs.length + 1 = (vs ++ [n]).length := by simp
    rw [count]
    simp only [calls]
    rw [← List.singleton_append (x := Effect.call _ _) (l := [_]),← List.append_assoc]
    exact advance (h.more n) decoded accepted nf rf (Route.newest _ vs n) value



variable {program : Program} {hop : Hop} {d : Snapshot} {b q : Process}
  {src : Entry} {front : List Action} {pool to asset : Address}

theorem suffix (hop : Hop) :
    hop.suffix (ServiceRouteSource.peer hop) =
      resolved hop.exact (Route.Build.count hop.order) (ServiceRouteSource.peer hop)
        (Route.Build.destination hop.order) hop.limits := by
  unfold Hop.suffix
  cases hop.exact <;> rfl

theorem destination (hop : Hop) (d : Snapshot) :
    Route.Build.destination hop.order = Route.Build.destination (order hop d) := by
  cases t : hop.transfer <;> simp [Route.Build.destination,Trade.Build.buyer,order,Hop.order,t]

theorem replay (args : ServiceRouteSource.Arguments program hop (snapshot b))
    (shape : ServiceRouteSource.Shape program hop src front)
    (direct : hop.lookup = false → pool.val = hop.target (snapshot b))
    (recipient : to.val = hop.recipient (snapshot b))
    (accepted : ServiceRouteSettlement.accepts hop (snapshot b) x n = true)
    (ok : (ambient (snapshot b)).Valid) (clean : DSL.Ambient.Clean s) (valid : Valid s)
    (coin : token s = asset.val) (nf : n < 2^256) (rf : r < 2^256)
    (amount : hop.exact = .input → n = arg (snapshot b) 0)
    (value : price hop.exact r (snapshot b).balance n = .success x) :
    let v := snapshot b
    Matches (ambient v) s (run (entry hop v s false)
      (live (ServiceRoutePrice.answers hop.exact n r ++ rs) tr (replies hop pool.val))
      (hop.suffix (ServiceRouteSource.peer hop)) [.uint] [ServiceRouteSource.result hop])
      (ServiceRouteSettlement.forward v pool to s hop.exact x n rs
        (tr ++ ServiceRoutePrice.effects b asset pool hop.exact n r)) := by
  let v := snapshot b
  let ord := order hop v
  have ready : Route.Ready (ambient v) s v.caller ord false (replies hop pool.val)
      (ServiceRouteSource.peer hop) pool.val :=
    ⟨ok,clean,valid,args.sender,args.valid,pool.isLt,
      fun tail => (args.operands s false pool.val direct tail).2.2.1⟩
  have decoded : ∀ g ∈ hop.limits, ord.args[g.idx]? =
      some (Token.arg v.input (4+32*g.idx)) := by
    intro g member
    have lt := shape.limits g member
    have eq := ServiceRouteSource.words hop v
    rw [show ord.args = _ from eq,List.getElem?_eq_getElem (by
      rw [ServiceRoute.values_length]
      simp [Hop.endpoint,Route.Build.entry,Route.Build.types]
      split <;> simp <;> omega)]
    simp [ServiceRoute.values,Token.arg]
  have count := (args.operands s false pool.val direct []).2.2.2.1
  have trace : calls (ambient v) s pool.val ord n r =
      ServiceRoutePrice.effects b asset pool hop.exact n r := by
    unfold calls
    rw [coin]
    change (match hop.exact with | .input => _ | .output => _) = _
    cases hop.exact <;> rfl
  have pay : paid (ambient v) s v.caller pool.val ord x n =
      ServiceRouteSettlement.forward v pool to s hop.exact x n := by
    unfold paid ServiceRouteSettlement.forward
    rw [recipient,← args.recipient]
    rfl
  dsimp only
  rw [suffix,ServiceRouteSource.result,count,destination,← trace,← pay]
  exact reduce ready decoded accepted nf rf amount value


open ServiceRouteSource (sameFactory history answers)
open ServiceSettlement (Receipt Delivered)
open ServiceRouteSettlement (forward accepts)
variable {raw : List Nat} {deps : Imports} {o : World.Execution.Outcome}
  {code : EVM.Bytes} {sites : ServiceRoutes.Sites} {j : World.Execution.State} {f : World.Frame}

def Executed (raw : List Nat) (deps : Imports) (program : Program) (hop : Hop)
    (b : Process) (asset pool to : Address) (q : Process) (r x n : Nat) (o : World.Execution.Outcome) (s : DSL.State) : Prop :=
  let v := snapshot b
  accepts hop v x n = true ∧ Receipt raw deps q o fun rs trace words =>
    (∀ prior, forward v pool to s hop.exact x n rs prior = some (⟨.success words,trace prior⟩,s)) ∧
    (DSL.Ambient.Clean s → Valid s →
      program.admits (.named hop.reader.name) (ambient v) (ServiceRouteSource.context hop v s false)
        (answers hop pool.val (ServiceRoutePrice.answers hop.exact n r ++ rs))
        ⟨.success words, trace (history hop v s pool.val ++ ServiceRoutePrice.effects b asset pool hop.exact n r)⟩ s)

theorem execute {plan ts receiver hs readers hops find query collect ends gas}
    (cert : ServiceRouteSource.Witness raw deps code plan ts receiver hs readers hops find sites
      query collect ends gas)
    (src : Translation raw deps program) (mem : hop ∈ hops)
    (verified : program.valid = true) (base : program.base.contract = DSL.Exchange.contract)
    (args : ServiceRouteSource.Arguments program hop (snapshot b))
    (ready : ServiceRoutes.Ready code sites j f hop asset pool to b)
    (ok : (ambient (snapshot b)).Valid)
    (nf : n < 2^256) (rf : r < 2^256)
    (amount : hop.exact = .input → n = arg (snapshot b) 0)
    (value : price hop.exact r (snapshot b).balance n = .success x)
    (same : snapshot q = snapshot b) (slot : sameFactory j f hop s)
    (coin : token s = asset.val)
    (accepted : accepts hop (snapshot q) x n = true)
    (paid : Delivered raw deps q o s (forward (snapshot q) pool to s hop.exact x n)) :
    Executed raw deps program hop b asset pool to q r x n o s := by
  rw [same] at accepted paid
  refine ⟨accepted,ServiceSettlement.Receipt.map paid ?_⟩
  intro rs trace words agree
  refine ⟨agree,?_⟩
  intro clean valid
  obtain ⟨e,front,shape,_⟩ := cert.entries src hop mem
  have action := (cert.observed src hop mem ready args s slot).2
  rw [ready.rw] at action
  have plan := replay (rs := rs) (tr := history hop (snapshot b) s pool.val)
    args shape ready.direct ready.to accepted ok clean valid coin nf rf amount value
  have addr : DSL.Ty.address.fits (snapshot b).caller = true := decide_eq_true args.sender
  rw [Program.admits,base,action]
  simp only [ServiceRouteSource.context,verified,ok,clean,addr,(valid.inject ok).pre,true_and]
  exact ((plan _ _).mpr (agree _)).2

end FormalEVM.IR.Auto.ServiceRouteModel
