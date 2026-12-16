import FormalEVM.IR.Auto.ServiceVisit
import FormalEVM.IR.Auto.ServiceRouteRefusal
import FormalEVM.IR.Auto.ServiceCallFailure

/-! Follow both checked continuations to the payment point. This works for
    any list of compiled hops, including user-defined guards and limits.
    The charge result is checked against the actual source translation. -/
namespace FormalEVM.IR.Auto.ServiceCollection
open World World.Execution Market Exchange ServiceReplay
open DSL.Service (Program Translation Answer)
open DSL.Exchange.Full
open ServiceRoutes (Hop Sites Settlements)
open ServiceRouteSource (bounded ambient answers history sameFactory Reads)
open ServiceRouteRefusal (Source Stopped rollback)
open ServiceRouteSettlement (accepts stack target Paths mode value)
open ServicePaymentResult (Payments)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

variable {prog : Program} {code : EVM.Bytes} {sites : Sites} {r : Hop}
  {j : State} {f : World.Frame} {p b : Process} {token peer to : Address}
  {x n reserve reject collect perform gas : Nat} {ex : Exit} {ends : Settlements}

def sold (r : Hop) (d : Snapshot) (x : Nat) := if r.exact == .input then arg d 0 else x

def answer (ex : Exit) : Answer := .abi (Wire.decode .bool ex).reply

def call (r : Hop) (d : Snapshot) (x : Nat) (token : Address) : DSL.Service.Invocation :=
  .abi token.val 0 Liquidity.transferFrom [d.caller,d.owner,sold r d x] .abi .closed

theorem refused {s : DSL.State} (coin : DSL.Exchange.token s = token.val)
    (bad : Wire.decode .bool ex ≠ .value 1) (d : Snapshot) (rs : List Answer) (tr : Liquidity.Trace) :
    ServiceRouteSettlement.forward d peer to s r.exact x n (answer ex :: rs) tr =
      Liquidity.stop s rs (tr ++ [.call (call r d x token) (answer ex)]) := by
  unfold ServiceRouteSettlement.forward Route.forward answer
  rw [coin]
  cases dec : Wire.decode .bool ex <;> try rfl
  rename_i amount
  have no : amount ≠ 1 := fun h => bad (h ▸ dec)
  simp only [Wire.Decoded.reply,Liquidity.ask,ite_eq_right no,ite_self]
  rfl

def Reflected (prog : Program) (r : Hop) (p : Process) (token peer : Address)
    (reserve n : Nat) (replies : List Answer) (tr : Liquidity.Trace) (s : DSL.State) : Prop :=
  let d := snapshot p
  let reads := history r d s peer.val ++ ServiceRoutePrice.effects p token peer r.exact n reserve
  Stopped prog d (fun rs => answers r peer.val (ServiceRoutePrice.answers r.exact n reserve ++
    replies ++ rs)) (reads ++ tr) s

theorem reflect (link : Source prog r (snapshot p))
    (ready : ServiceRoutes.Ready code sites j f r token peer to p)
    (accepted : accepts r (snapshot p) x n = true)
    (nw : n < EVM.modulus) (rw : reserve < EVM.modulus)
    (input : r.exact = .input → n = arg (snapshot p) 0)
    (price : DSL.Exchange.price r.exact reserve (snapshot p).balance n = .success x)
    {replies : List Answer} {tr : Liquidity.Trace}
    (stop : ∀ {s : DSL.State}, DSL.Exchange.token s = token.val → ∀ rs before,
      ServiceRouteSettlement.forward (snapshot p) peer to s r.exact x n (replies ++ rs) before =
        Liquidity.stop s rs (before ++ tr))
    {s : DSL.State} (slot : sameFactory j f r s)
    (clean : DSL.Ambient.Clean s) (valid : DSL.Exchange.Valid s)
    (coin : DSL.Exchange.token s = token.val) :
    Reflected prog r p token peer reserve n replies tr s := by
  obtain ⟨_,_,shape⟩ := link.shape
  refine link.stoppedMatches clean valid ?_
  intro rs
  rw [link.args.pricing shape link.scope s false peer.val ready.direct
    (ServiceRouteSource.observed ready slot).1 peer.isLt ready.tests]
  have h := ServiceRouteModel.replay (rs:=replies ++ rs) (tr:=history r (snapshot p) s peer.val)
    link.args shape ready.direct ready.to accepted link.valid clean valid coin nw rw input price
  dsimp only at h
  rw [stop coin] at h
  rw [List.append_assoc]
  exact h

def ack : Answer := .abi (.returned 1)
def peerReply := ServiceReserveHistory.answer

theorem peerRefused {a : Process} {s : DSL.State}
    (same : a.env.data = p.env.data)
    (coin : DSL.Exchange.token s = token.val)
    (bad : PeerCall.result ex = none) (rs : List Answer) (tr : Liquidity.Trace) :
    ServiceRouteSettlement.forward (snapshot p) peer to s r.exact x n
        (ack :: peerReply ex :: rs) tr =
      Liquidity.stop s rs (tr ++ [.call (call r (snapshot p) x token) ack,
        .call ((mode r.exact x).request a (value r.exact x n) peer to) (peerReply ex)]) := by
  unfold ServiceRouteSettlement.forward Route.forward peerReply
  rw [coin]
  rcases ServiceReserveHistory.answer_cases bad with bad | bad <;> rw [bad] <;>
    simp only [ack,Liquidity.ask,Route.payABI,List.append_assoc,List.cons_append,List.nil_append,
      Bool.false_and,Bool.false_eq_true,↓reduceIte]
  all_goals unfold call sold
  all_goals cases r.exact <;> simp only [mode,Market.Peer.Mode.request,Market.Peer.Mode.args,
    Market.Peer.word,Pure.input,same] <;> rfl

def Matches (prog : Program) (r : Hop) (j : State) (f : World.Frame)
    (token peer : Address) (p b : Process) (n : Nat) (replies : List Answer)
    (tr : Liquidity.Trace) : Prop :=
  ∃ reserve, ∀ s, sameFactory j f r s →
    Reads f.owner (answers r peer.val (ServiceRoutePrice.answers r.exact n reserve))
      (history r (snapshot p) s peer.val ++ ServiceRoutePrice.effects p token peer r.exact n reserve)
      b.observations ∧
    (DSL.Ambient.Clean s → DSL.Exchange.Valid s → DSL.Exchange.token s = token.val →
      Reflected prog r p token peer reserve n replies tr s)

/-- Every arrival at a funded collection point uses this exact request and
    frame. No successful top-level result or token behaviour is required. -/
def Check (prog : Program) (r : Hop) (j : State) (f : World.Frame)
    (token peer to : Address) (p b : Process) (x n : Nat)
    (ends : Settlements) (perform gas : Nat) : Prop :=
  let k := (ends r.exact).collected
  let amount := sold r (snapshot b) x
  let tail := stack r.exact x n peer to
  let q := ServiceCharge.ready b perform gas k amount token tail
  let req := ServiceCharge.request b amount
  run j f = eval j b ∧
  call r (snapshot p) x token = Market.Request.write token req ∧
  q.observations = b.observations ∧
  (Transfer.fee q token ≤ q.env.gas →
    (∀ ex fin launched, ServiceCharge.Refusal q token req (k::tail) ex fin launched →
      ServiceCharge.Observed q token req ex fin launched ∧
      (∃ o, run j f = some o ∧ Gate.rejected j fin 46 = some o ∧ o.pending = j ∧
        o.exit.success = false ∧ o.observed = fin.observations) ∧
      Matches prog r j f token peer p b n [answer ex] [.call (call r (snapshot p) x token) (answer ex)]) ∧
    (q.journal.depth + 1 ≤ 1024 → ∀ a, ServiceCharge.Returned q token req k tail a →
      run j f = eval j a ∧
      Payments b.env.owner b.observations [ack] [.call (call r (snapshot p) x token) ack]
        a.observations a.journal.ledger.state.logs ∧
      ServicePeerPayment.Refusals j f a (mode r.exact x) (value r.exact x n) peer to
        fun ex => Matches prog r j f token peer p b n [ack,peerReply ex]
          [.call (call r (snapshot p) x token) ack,
           .call ((mode r.exact x).request a (value r.exact x n) peer to) (peerReply ex)]))

variable {paid left right : Nat} {fee : ServiceRouteSettlement.Fee}

theorem chargeAt
    (charge : ServiceCharge.Certificate code reject collect perform gas)
    (payment : ServicePeerPayment.Certificate code reject paid
      ⟨(ends .input).collected,left⟩ ⟨(ends .output).collected,right⟩)
    (opened : ServicePaymentResult.Open code b)
    (cpu : b.cpu = ⟨collect,sold r (snapshot b) x :: (ends r.exact).collected ::
      stack r.exact x n peer to,b.cpu.memory⟩)
    (size : b.cpu.memory.length = 64)
    (slot : (project b.journal b.env.owner).current 0 = token.val)
    (fit : x < EVM.modulus) (j : State) :
    eval j b = ServiceCharge.outcome j b perform gas (ends r.exact).collected
      (sold r (snapshot b) x) token (stack r.exact x n peer to) (eval j) ∧
      sold r (snapshot b) x < EVM.modulus := by
  have width : sold r (snapshot b) x < EVM.modulus := by
    unfold sold
    split
    · exact EVM.read_lt 32 _
    exact fit
  have ok := payment.checked (ServiceRouteSettlement.mode r.exact x)
  simp only [ServicePeerPayment.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨charge.checked opened.img cpu size width slot ?_ ?_ j,width⟩
  · cases r.exact <;> exact Nat.le_of_ble_eq_true rfl
  · have valid := ok.1.1.2.1
    cases side : r.exact <;> rw [side] at valid <;> exact valid

def charged (r : Hop) (ends : Settlements) (collect : Nat) (fee : ServiceRouteSettlement.Fee)
    (b : Process) (x n : Nat) (peer to : Address) :=
  next b (fee (snapshot b) x n peer to b.cpu.memory)
    (target (snapshot b) ends collect r.exact x n peer to b.cpu.memory) b.journal

theorem checked {query exit peerGas : Nat}
    (prices : ServiceRoutePrice.History code sites ends query reject exit peerGas)
    (charge : ServiceCharge.Certificate code reject collect perform gas)
    (payment : ServicePeerPayment.Certificate code reject paid
      ⟨(ends .input).collected,left⟩ ⟨(ends .output).collected,right⟩)
    (paths : Paths code reject collect ends r fee)
    (link : Source prog r (snapshot p))
    (ready : ServiceRoutes.Ready code sites j f r token peer to p)
    (hit : Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint)
    (parent : run j f = eval j p)
    (visit : Visits (ServiceRoutePrice.replay j p query reject exit peerGas ends token peer to r.exact) b x n)
    (accepted : accepts r (snapshot b) x n = true)
    (funded : fee (snapshot b) x n peer to b.cpu.memory ≤ b.env.gas) :
    Check prog r j f token peer to p (charged r ends collect fee b x n peer to) x n ends perform gas := by
  obtain ⟨⟨opened,fit,cpu,size,slot⟩,step,reserve,nw,rw,input,price,same,seen⟩ :=
    prices.visit ready visit
  have tag : Region.sig (snapshot b).input = ServiceRoute.tag r.endpoint := by
    rw [same,ready.snap]; exact hit
  have limit := (paths (snapshot b) x n peer to b.cpu.memory tag).eval payment.gate.deny
    opened.img cpu j (eval j) rfl
  rw [CheckedPath.resume,ite_eq_left accepted,Market.Exact.low,ite_eq_right (Nat.not_lt.mpr funded)] at limit
  let dest := charged r ends collect fee b x n peer to
  have ran : run j f = eval j dest := parent.trans (step.trans limit)
  have openDest : ServicePaymentResult.Open code dest := opened.next _ _
  obtain ⟨invoke,width⟩ := chargeAt (r:=r) (peer:=peer) (to:=to) (n:=n) charge payment
    openDest rfl size slot fit j
  have binding : call r (snapshot p) x token =
      Market.Request.write token (ServiceCharge.request dest (sold r (snapshot dest) x)) := by
    rw [←same]; rfl
  refine ⟨ran,binding,rfl,?_⟩
  rw [same] at accepted
  have fail {replies : List Answer} {tr : Liquidity.Trace}
      (stop : ∀ {s : DSL.State}, DSL.Exchange.token s = token.val → ∀ rs before,
        ServiceRouteSettlement.forward (snapshot p) peer to s r.exact x n (replies ++ rs) before =
          Liquidity.stop s rs (before ++ tr)) :
      Matches prog r j f token peer p dest n replies tr :=
    ⟨reserve,fun s factory => ⟨seen s factory,fun clean valid coin =>
      reflect link ready accepted nw rw input price stop factory clean valid coin⟩⟩
  intro access
  constructor
  · intro ex fin launched refusedAt
    obtain ⟨failure,bad,obs⟩ := refusedAt.checked charge.shared openDest width access j (eval j)
    obtain ⟨o,out,restore,denied,record⟩ := rollback j fin 46
    refine ⟨obs,⟨o,ran.trans (invoke.trans (failure.trans out)),out,restore,denied,record⟩,fail ?_⟩
    exact fun coin rs tr => refused (r:=r) coin bad (snapshot p) rs tr
  · intro depth a returned
    obtain ⟨resumed,started,frame,pc,items,hist⟩ :=
      returned.resume charge.shared openDest width access depth j (eval j)
    have parent := ran.trans (invoke.trans resumed)
    refine ⟨parent,by rw [binding]; exact hist,
      payment.refusals _ started ?_ items j parent _ ?_⟩
    · rw [pc]
      cases r.exact <;> rfl
    intro ex bad
    have data : a.env.data = p.env.data :=
      (congrArg (fun f : World.Frame => f.data) frame).trans
        (congrArg (fun d : Snapshot => d.input.data) same)
    exact fail fun coin rs tr => peerRefused (r:=r) data coin bad rs tr

/-- The prefix is the same verified executable prefix for all continuations.
    The dependent conclusion turns any visit to a payment into a check of
    the real parent execution, without postulating a reachable CPU state. -/
def Failures (prog : Program) (code : EVM.Bytes) (ts : Targets) (hs : List Header)
    (hops : List Hop) (reject find lookup collect perform gas : Nat)
    (l : ServiceFirstRead.Layout) : Prop :=
  ∀ r ∈ hops, ∀ (j : State) (f : World.Frame) (token factory : Address),
    j.ledger.code f.codeAt = code → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = ServiceRoute.tag r.endpoint →
    f.codeAt = f.owner → j.ledger.balance f.owner < EVM.modulus →
    (project j f.owner).current 0 = token.val →
    (r.lookup = true → (project j f.owner).current Find.slot = factory.val) →
    ∃ h ∈ hs, h.matchesSource prog ts r.endpoint = true ∧ h.before = none ∧
      let d := snapshot (start j f)
      h.accepts d = true → r.valid d → ¬ Gate.locked j f.owner → f.readOnly = false →
      ∃ path : ServiceRoutes.EntryPath r code reject find,
      ∃ fee, Paths code reject collect l.ends r fee ∧
        let first := fun g => path.outcome j (atEntry j f g r.reader.finish (r.stack d)) lookup factory
        Resumed j f (fun g => first g (fun p _ _ => eval j p))
          (fun g => ∀ p peer to, Visits (first g) p peer to → ∀ b x n,
            Visits (ServiceRoutePrice.replay j p l.query reject l.exit l.gas l.ends token peer to r.exact)
              b x n → accepts r (snapshot b) x n = true →
            fee (snapshot b) x n peer to b.cpu.memory ≤ b.env.gas →
            Check prog r j f token peer to p (charged r l.ends collect fee b x n peer to)
              x n l.ends perform gas)

theorem certify {raw deps q ts receiver hs rs hops find lookup query exit peerGas}
    (c : ServiceRouteSource.Certificate raw deps code q ts receiver hs rs hops find sites
      query collect ends lookup)
    (prices : ServiceRoutePrice.Certificate code sites ends query (GatedBucket.rejectPC q) exit peerGas)
    (charge : ServiceCharge.Certificate code (GatedBucket.rejectPC q) collect perform gas)
    (payment : ServicePeerPayment.Certificate code (GatedBucket.rejectPC q) paid
      ⟨(ends .input).collected,left⟩ ⟨(ends .output).collected,right⟩)
    (bounds : hops.all bounded = true) (src : Translation raw deps prog)
    (parsed : prog.valid = true ∧ prog.base.contract = DSL.Exchange.contract) :
    Failures prog code ts hs hops (GatedBucket.rejectPC q) find lookup collect perform gas
      ⟨query,exit,peerGas,ends⟩ := by
  intro r mem j f token factory img native hit owner cash slot reg
  obtain ⟨h,member,matched,before,entry⟩ := c.routes.methods src r mem j f img native hit
  refine ⟨h,member,matched,before,?_⟩
  intro d admit ok free write
  obtain ⟨e,front,shape,decode⟩ := c.entries src r mem
  have args := decode (d:=d) hit matched admit f.sender.isLt ok
  have env : (ambient d).Valid := by
    refine ⟨f.owner.isLt,cash,j.ledger.state.timestamp.isLt,?_⟩
    change d.input.value ≤ d.balance
    rw [args.free]
    exact Nat.zero_le _
  have link : Source prog r d :=
    ⟨parsed.1,parsed.2,⟨e,front,shape⟩,List.all_eq_true.mp bounds r mem,args,env⟩
  obtain ⟨fee,paths⟩ := ServiceRouteSettlement.paths (sites:=ends) (c.routes.priced r mem)
  let path := c.routes.paths r mem
  have aligned := eq_of_beq (List.all_eq_true.mp c.routes.connected r mem)
  have width := c.routes.toCertificate.addresses src mem d f.sender.isLt ok
  refine ⟨path,fee,paths,?_⟩
  intro first
  obtain ⟨g,run⟩ := entry
  rw [ite_eq_left (And.intro admit ok),ite_eq_right free] at run
  refine ⟨g,?_⟩
  split
  next low => exact run.trans (ite_eq_left low)
  next enough =>
    rw [ite_eq_right enough] at run
    have follow := path.arrived c.registry img owner cash slot reg aligned ok width g
    refine ⟨run.trans (follow _ (fun _ _ _ _ => rfl)),?_⟩
    intro p peer to visit b x n second accepted funded
    obtain ⟨ready,ran⟩ := visit.cut (fun p a t => ServiceRoutes.Ready code sites j f r token a t p)
      (fun k cont => run.trans (follow k cont))
    have same : snapshot p = d := ready.snap
    rw [←same] at link
    exact checked prices.history charge payment paths link ready hit ran second accepted funded

end FormalEVM.IR.Auto.ServiceCollection
