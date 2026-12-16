import FormalEVM.IR.Auto.ServiceRouteTiming
import FormalEVM.IR.Auto.ServiceStaticGas
import FormalEVM.IR.Auto.ServiceTimedFunding

/-! Sufficient funding for routed trades from byte zero to the price kernel.
    A run with a registry lookup carries the actual read and child receipt.
    The guarded suffix may require additional bounds on the final observations. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution ServiceReplay ServiceSwapGas
open World hiding Bytes
open ServiceQuotes (ChildBudget)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {c : Limits} {b : ChildBudget} {j : State} {f : World.Frame}
  {token factory : Address} {tail fee reject pc : Nat} {P : Option Outcome → Prop}
  {code : Bytes}

private theorem underLinear {p q : Process} (path : Gate.Linear p fee q)
    (write : q.env.readOnly = p.env.readOnly)
    (next : P (eval j q) → Funded c token q tail (eval j q)) :
    P (eval j p) → Funded c token p (fee + tail) (eval j p) := by
  rw [Market.Exact.adv path (j:=j) rfl]
  exact ServicePeerGas.underTimed next path.seen write path.gas

/-- Transfer path-dependent assumptions only to the selected continuation. -/
theorem ServiceReplay.TimedPath.underFundedMax {ok : Prop} {xs : List Nat}
    (path : TimedPath code (snapshot (start j f)) ⟨5,[],[]⟩ ok pc reject xs fee)
    (gate : Gate.Installed code reject) (img : j.ledger.code f.codeAt = code)
    (native : World.Calls.precompile f.codeAt = false)
    (follow : ok → ¬ Gate.locked j f.owner → let q := atEntry j f fee pc xs
      P (eval j q) → Funded c token q tail (eval j q)) :
    P (World.Execution.run j f) →
    Funded c token (start j f) (115 + fee + max 5 tail) (World.Execution.run j f) := by
  by_cases pass : ok ∧ ¬ Gate.locked j f.owner
  · subst code
    have pre := Gate.Check.opened (p:=start j f) gate.gate
      (by change (0:Nat) ≤ 1022; decide) (by simpa [Gate.locked,start] using pass.2)
    unfold TimedPath at path
    rw [ite_eq_left pass.1] at path
    have trace : Gate.Linear (start j f) (115+fee) (atEntry j f fee pc xs) :=
      pre.trans (path _ rfl rfl rfl)
    rw [World.Execution.run,native]
    simp only [Bool.false_eq_true,↓reduceIte]
    intro meter
    exact (underLinear trace rfl (follow pass.1 pass.2) meter).weaken
      (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  exact fun _ => path.fundedMax gate img native (fun yes free => (pass ⟨yes,free⟩).elim)

/-- A registry read need only fund the suffix for an actual clean answer.
    Guard the continuation in the proof to avoid assumptions about unreachable
    journals, e.g. a registry returning an address without a matching read. -/
theorem ServiceFind.Certificate.funded {atFind gas input output ret : Nat}
    {p : Process} {asset : Address} {xs : List Nat}
    (h : ServiceFind.Certificate code reject atFind gas input output)
    (img : image p = code) (here : p.cpu.pc = atFind)
    (stack : p.cpu.stack = asset.val::ret::xs)
    (slot : (project p.journal p.env.owner).current Market.Find.slot = factory.val)
    (width : xs.length ≤ 1017) (valid : ret ∈ jumpdests code)
    (known : c.bounded → b.isSome)
    (resume : ∀ a x, let q := Market.Find.readyAt gas p asset ret xs
      run (StaticRead.entry q factory) (StaticRead.child q factory (Exchange.Factory.query asset)) = some a →
      StaticRead.answer a.exit = some x →
      let t := ServiceFind.back p gas factory asset ret xs a x
      P (eval j t) → Funded c token t tail (eval j t)) :
    P (eval j p) → ServiceStaticGas.Metered b factory (eval j p) →
    Funded c token p (ServiceStaticGas.searchBudget b tail) (eval j p) := by
  classical
  let validAt := fun t => P (eval j t) → Funded c token t tail (eval j t)
  let k := fun (t : Process) (_ : Nat) => if validAt t then eval j t else none
  rw [h.withContinuation img here stack slot width valid j k (by
    intro a x q ran decoded t
    exact (ite_eq_left (show validAt t from resume a x ran decoded)).symm)]
  apply ServiceStaticGas.underSearch known
  intro t x
  unfold k
  split
  · assumption
  · intro _ o done; contradiction

/-- Guard prices are bounds on every rejection path, and exact on entry
    into the continuation. This also works with memory from earlier calls. -/
theorem ServiceReplay.TimedPath.under {ok : Prop} {p : Process} {xs : List Nat} {m : Bytes}
    (path : TimedPath (image p) (snapshot p) p.cpu ok pc reject xs fee m)
    (deny : Gate.Deny (image p) reject)
    (follow : ok → let q := next p fee ⟨pc,xs,m⟩ p.journal
      P (eval j q) → Funded c token q tail (eval j q)) :
    P (eval j p) → Funded c token p (fee + max 5 tail) (eval j p) := by
  unfold TimedPath at path
  split at path
  next pass =>
    intro ok
    exact (underLinear (path p rfl rfl rfl) rfl (follow pass) ok).weaken
      (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  next =>
    obtain ⟨g,le,ys,room,steps⟩ := path
    intro _
    rw [Gate.Deny.linear (q:=next p g ⟨reject,ys,m⟩ p.journal) deny (steps p rfl rfl rfl) rfl room j]
    exact ServiceSwapGas.denied (by omega)

namespace ServiceRoutes
open ServiceTrades (GuardCosts)
variable {sites : Sites} {r : Hop} {find gas : Nat}
  {pr : Process} {peer recipient : Address}

private theorem sharedFunded (path : EntryPath r code reject find)
    (timed : timedShared code r.resume r.pricing reject r.shared fee)
    (deny : Gate.Deny code reject) (img : j.ledger.code f.codeAt = code)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (aligned : r.pricing = (sites r.exact).2)
    (ok : r.valid (snapshot (start j f))) (rw : f.readOnly = false)
    (cpu : pr.cpu = ⟨r.resume,[peer.val,recipient.val],pr.cpu.memory⟩)
    (ledger : pr.journal.ledger = (writeTransient j f.owner 0 1).ledger)
    (frame : pr.env = {f with gas := pr.env.gas})
    (size : pr.cpu.memory.length ≤ 64)
    (to : recipient.val = r.recipient (snapshot (start j f)))
    (direct : r.lookup = false → peer.val = r.target (snapshot (start j f)))
    (observed : Observed j f r peer pr.observations)
    (resume : ∀ t a dst, Ready code sites j f r token a dst t →
      P (eval j t) → Funded c token t tail (eval j t)) :
    P (eval j pr) → Funded c token pr (fee + max 5 tail) (eval j pr) := by
  have same : image pr = code := by rw [image,ledger,frame]; exact img
  have snap : snapshot pr = snapshot (start j f) := by rw [snapshot,ledger,frame]; rfl
  have busy : Gate.locked pr.journal pr.env.owner := by
    rw [Gate.locked,ledger,frame]; exact Gate.acquired (start j f)
  have checked := timed (snapshot pr) peer.val recipient.val pr.cpu.memory
  rw [←cpu,←same] at checked
  apply checked.under (by rwa [same])
  intro tests
  rw [←snap] at ok to direct
  have bal : (snapshot pr).balance < modulus := by rw [snap]; exact cash
  have asset : (project pr.journal pr.env.owner).current 0 = token.val := by
    rw [project,ledger,frame]; exact slot
  refine resume _ peer recipient ⟨same,?_,asset,bal,fun h => path.positive _ _ h ok.2 tests,?_,size,busy,
    ?_,snap,tests,to,?_,direct,ok,observed,ledger⟩
  · rw [←aligned]; rfl
  · change pr.env.readOnly = false
    rw [frame]; exact rw
  · change pr.env.codeAt = pr.env.owner
    rw [frame]; exact owner
  · simp only [next]
    conv => lhs; rw [frame]

/-- The target can already be the peer. In that case the registry role
    has no cost and requires no metering assumption. -/
def resolveBudget (r : Hop) (b : ChildBudget) (tail : Nat) :=
  if r.lookup then ServiceStaticGas.searchBudget b tail else tail

private theorem arrivalFunded (path : EntryPath r code reject find)
    (timed : timedShared code r.resume r.pricing reject r.shared fee)
    (registry : ServiceFind.Certificate code reject find gas (sites .input).1 (sites .output).1)
    (img : j.ledger.code f.codeAt = code) (owner : f.codeAt = f.owner)
    (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (lookup : r.lookup = true → (project j f.owner).current Market.Find.slot = factory.val)
    (aligned : r.pricing = (sites r.exact).2)
    (ok : r.valid (snapshot (start j f)))
    (width : let d := snapshot (start j f)
      (address (r.target d)).val = r.target d ∧ (address (r.recipient d)).val = r.recipient d)
    (rw : f.readOnly = false) (g : Nat)
    (known : r.lookup = true → c.bounded → b.isSome)
    (resume : ∀ t a dst, Ready code sites j f r token a dst t →
      P (eval j t) → Funded c token t tail (eval j t)) :
    let d := snapshot (start j f)
    let p := atEntry j f g r.reader.finish (r.stack d)
    let u := r.arrival find p
    P (eval j u) → (r.lookup = true → ServiceStaticGas.Metered b factory (eval j u)) →
    Funded c token u (resolveBudget r b (fee + max 5 tail)) (eval j u) := by
  intro d p u
  let asset := address (r.target d)
  let to := address (r.recipient d)
  have book : u.journal.ledger = (writeTransient j f.owner 0 1).ledger := rfl
  have sameInput : snapshot p = d := rfl
  have env : u.env = {f with gas := u.env.gas} := rfl
  intro pass meter
  unfold resolveBudget
  split
  next yes =>
    have cpu : u.cpu = ⟨find,[asset.val,r.resume,to.val],[]⟩ := by
      dsimp only [u,Hop.arrival,next,asset,to]
      rw [ite_eq_left yes,sameInput,width.1,width.2]
    have image' : image u = code := by rw [image,book,env]; exact img
    have slot' : (project u.journal u.env.owner).current Market.Find.slot = factory.val := by
      rw [project,book,env]; exact lookup yes
    refine registry.funded (p:=u) (asset:=asset) (factory:=factory) (ret:=r.resume)
      (xs:=[to.val]) (P:=P) image' (congrArg EVM.Frame.pc cpu) (congrArg EVM.Frame.stack cpu)
      slot' (by simp) path.resume (known yes) ?_ pass (meter yes)
    intro a x q ran dec t
    have same : t.journal.ledger = u.journal.ledger :=
      (StaticRead.ledger ran [r.resume,to.val]).trans (ServiceFind.readyLedger u gas asset r.resume [to.val])
    have size : t.cpu.memory.length ≤ 64 := by
      have len : q.cpu.memory.length = 36 := by
        simp only [q,Market.Find.readyAt_memory,Market.Find.payload,cpu,List.length_append,Exchange.Factory.length]
        rfl
      change (StaticRead.memory q a.exit).length ≤ 64
      rw [StaticRead.memory_length (show 32 ≤ q.cpu.memory.length by omega),len]; decide
    have frame : t.env = {f with gas := t.env.gas} := by
      have stable : t.env = {u.env with gas := t.env.gas} := by
        dsimp only [t,ServiceFind.back,ServiceFind.finish,Gate.back,next,StaticRead.finish,
          Market.Find.readyAt,applyStorage]
      exact stable.trans (congrArg (fun e : World.Frame => {e with gas := t.env.gas}) env)
    have clean : (address x).val = x := Nat.mod_eq_of_lt (StaticRead.clean dec)
    refine sharedFunded (peer:=address x) (recipient:=to) (pr:=t) path timed
      registry.gate.deny img owner cash slot aligned ok rw ?_ (same.trans book) frame size
      width.2 ?_ ?_ resume
    · rw [clean]; rfl
    · simp [yes]
    · rw [Observed,ite_eq_left yes]
      refine ⟨q,factory,asset,a,lookup yes,width.1,rfl,ran,
        registry.blocked (p:=u) (asset:=asset) (target:=factory) (ret:=r.resume)
          (xs:=[to.val]) image' owner (r.held find p) ran,?_,rfl⟩
      rwa [clean]
  next no =>
    refine sharedFunded (peer:=asset) (recipient:=to) (pr:=u) path timed
      registry.gate.deny img owner cash slot aligned ok rw ?_ book env ?_
      width.2 (fun _ => width.1) ?_ resume pass
    · dsimp only [u,Hop.arrival,next,Hop.stack]
      rw [ite_eq_right no,sameInput]
      dsimp only [asset,to]; rw [width.1,width.2]
    · dsimp only [u,Hop.arrival,next]
      rw [ite_eq_right no]; exact Nat.zero_le 64
    · rw [Observed,ite_eq_right no]; rfl

/-- Cost of lock test, timed ABI guard, lock write, optional registry
    read, post-lookup tests, and the supplied budget from the price site. -/
def frameBudget (q : Bucket.Plan) (hs : List Header) (costs : GuardCosts)
    (r : Hop) (b : ChildBudget) (tail : Nat) :=
  115 + prefixCost q hs costs r + max 5
    (105 + (if r.lookup then 17 else 11) + resolveBudget r b (sharedCost costs r + max 5 tail))

variable {raw : List Nat} {deps : DSL.Service.Imports} {prog : DSL.Service.Program}
  {q : Bucket.Plan} {ts : Targets} {receiver query collect : Nat} {hs : List Header}
  {rs : List Decoder} {hops : List Hop} {settlements : Settlements} {costs : GuardCosts}

/-- Endpoint-independent rule from the actual world entry point. The
    continuation sees the original selector and the post-lookup state.
    The factory meter applies to observations including any nested calls. -/
theorem frameFunded
    (exec : Execution raw deps code q ts receiver hs rs hops find sites query collect settlements)
    (timed : Priced code (GatedBucket.rejectPC q) hops costs)
    (registry : ServiceFind.Certificate code (GatedBucket.rejectPC q) find gas
      (sites .input).1 (sites .output).1)
    (src : DSL.Service.Translation raw deps prog) (mem : r ∈ hops)
    (hit : Region.sig (Pure.input f) = ServiceRoute.tag r.endpoint)
    (img : j.ledger.code f.codeAt = code) (native : World.Calls.precompile f.codeAt = false)
    (owner : f.codeAt = f.owner) (cash : j.ledger.balance f.owner < modulus)
    (slot : (project j f.owner).current 0 = token.val)
    (lookup : r.lookup = true → (project j f.owner).current Market.Find.slot = factory.val)
    (known : r.lookup = true → c.bounded → b.isSome)
    (next : ∀ proc peer to, Ready code sites j f r token peer to proc →
      Region.sig (snapshot proc).input = ServiceRoute.tag r.endpoint →
      P (eval j proc) → Funded c token proc tail (eval j proc))
    (ok : P (World.Execution.run j f))
    (meter : r.lookup = true → ServiceStaticGas.Metered b factory (World.Execution.run j f)) :
    Funded c token (start j f) (frameBudget q hs costs r b tail) (World.Execution.run j f) := by
  let d := snapshot (start j f)
  let g := prefixCost q hs costs r
  let p := atEntry j f g r.reader.finish (r.stack d)
  let Q := fun o => P o ∧ (r.lookup = true → ServiceStaticGas.Metered b factory o)
  obtain ⟨_,_,_,_,path⟩ := timedPrefix (d:=d) exec.toCertificate src mem hit timed
  unfold frameBudget
  refine path.underFundedMax (P:=Q) registry.gate img native ?_ ⟨ok,meter⟩
  intro pass _
  change Q (eval j p) → Funded c token p _ (eval j p)
  rw [(exec.paths r mem).eval (p:=p) img rfl j]
  unfold Hop.proceed
  split
  next static => exact fun _ => stopped (.inl static)
  next write =>
    have suffix := arrivalFunded (b:=b) (c:=c) (P:=P) (tail:=tail)
      (exec.paths r mem) (timed.shared r mem) registry img owner cash slot lookup
      (eq_of_beq (List.all_eq_true.mp exec.connected r mem)) pass.2
      (exec.toCertificate.addresses src mem d f.sender.isLt pass.2)
      (Bool.eq_false_iff.mpr write) g known
      (fun t a dst ready => next t a dst ready (by rw [ready.snap]; exact hit))
    exact ServicePeerGas.underTimed (P:=Q) (p:=p) (q:=r.arrival find p)
      (j:=j) (fee:=105 + if r.lookup then 17 else 11)
      (fun both => suffix both.1 both.2) rfl rfl (by simp only [Hop.arrival,Gate.acquire,
        Gate.write,World.Execution.next,Nat.sub_sub])

end ServiceRoutes
end FormalEVM.IR.Auto
