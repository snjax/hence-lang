import FormalEVM.IR.Auto.ServiceRoutePrefix

/-! Match the DSL history against complete STATICCALL subtrees. A child
    can make further calls, all of which belong to the same top-level read.
    No contract or behaviour is assumed at the registry address. -/
namespace FormalEVM.IR.Auto.ServiceRouteSource
open DSL.Service DSL.Exchange.Full.Liquidity
open ServiceReplay
open ServiceRoutes (Ready Hop Sites Settlements)
open World Exchange
open World.Execution hiding Invocation run

def matchRead (pool : Address) (req : Invocation) (ans : Answer) (o : Observation) : Bool :=
  match req with
  | .send .. => false
  | .abi _ _ sig .. =>
    decide (req.static false = true ∧ o.kind = .staticCall ∧
      (ServiceRoute.message req).map (fun i => (i.data,i.value)) = some (o.frame.data,o.frame.value) ∧
      req.target = o.frame.codeAt.val ∧ o.frame.readOnly = true ∧
      o.frame.owner = o.frame.codeAt ∧ o.frame.sender = pool ∧
      ans = .abi (Wire.decode sig.output o.exit).reply)

inductive Reads (pool : Address) : List Answer → Trace → List Observation → Prop where
  | nil : Reads pool [] [] []
  | cons {q : World.Execution.State} {f : World.Frame} {a : World.Execution.Outcome}
      {req : Invocation} {ans : Answer} {rs tr os}
      (ran : World.Execution.run q f = some a)
      (covered : Gate.Covered pool q f a)
      (matched : matchRead pool req ans ⟨.staticCall,f,a.exit,a.gasLeft⟩ = true)
      (tail : Reads pool rs tr os) :
      Reads pool (ans :: rs) (.call req ans :: tr) ((⟨.staticCall,f,a.exit,a.gasLeft⟩ :: a.observed) ++ os)

/-- The actual first answer has the width required by the called signature.
    A missing, malformed or reverted reply cannot supply a price input. -/
theorem Reads.firstFits {pool n addr value sig args mode policy rs tr os}
    (reads : Reads pool (.abi (.returned n) :: rs)
      (.call (.abi addr value sig args mode policy) (.abi (.returned n)) :: tr) os) :
    sig.output.fits n = true := by
  cases reads with
  | cons _ _ matched _ =>
    have reply := (of_decide_eq_true matched).2.2.2.2.2.2.2
    exact Wire.reply_fits (Answer.abi.inj reply).symm

/-- Includes nested calls even though the DSL only records the direct reads. -/
theorem Reads.blocked {pool rs tr os} (reads : Reads pool rs tr os) :
    ∀ o ∈ os, Gate.Blocked pool o := by
  induction reads with
  | nil => simp
  | cons _ covered _ _ tail =>
    intro o mem
    exact (List.mem_append.mp mem).elim (covered.observations .staticCall o) (tail o)

theorem observedFactory {pool target asset : Address} {q : World.Execution.Process}
    {a : World.Execution.Outcome} (owner : q.env.owner = pool) :
    matchRead pool (Factory.request target asset) (Factory.reply a.exit)
      ⟨.staticCall,StaticRead.child q target (Factory.query asset),a.exit,a.gasLeft⟩ = true := by
  unfold matchRead Factory.request
  dsimp only
  apply decide_eq_true
  exact ⟨rfl,rfl,congrArg (Option.map (fun i : EVM.Input => (i.data,i.value))) (Factory.message target asset),
    rfl,rfl,rfl,owner,rfl⟩

private theorem factoryRead {pool target asset peer : Address} {q : World.Execution.Process}
    {a : World.Execution.Outcome} (owner : q.env.owner = pool)
    (dec : StaticRead.answer a.exit = some peer.val) :
    matchRead pool (Factory.request target asset) (.abi (.returned peer.val))
      ⟨.staticCall,StaticRead.child q target (Factory.query asset),a.exit,a.gasLeft⟩ = true := by
  have reply : .abi (.returned peer.val) = Factory.reply a.exit := by
    unfold Factory.reply
    unfold StaticRead.answer at dec
    cases eq : Wire.decode .address a.exit <;> rw [eq] at dec <;> simp [StaticRead.value] at dec
    rw [dec]; rfl
  rw [reply]
  exact observedFactory (a := a) owner

def sameFactory (j : World.Execution.State) (f : World.Frame) (r : Hop) (s : DSL.State) : Prop :=
  r.lookup = true → s (.scalar "factory") = (project j f.owner).current Market.Find.slot

theorem observedReads {j f r peer obsList s}
    (obs : ServiceRoutes.Observed j f r peer obsList) (slot : sameFactory j f r s) :
    (r.lookup = true → s (.scalar "factory") < 2^160) ∧
    ∀ {rs tr os}, Reads f.owner rs tr os → Reads f.owner (answers r peer.val rs)
      (history r (snapshot (start j f)) s peer.val ++ tr) (obsList ++ os) := by
  unfold ServiceRoutes.Observed at obs
  split at obs
  next yes =>
    obtain ⟨q,target,asset,a,hj,ha,hq,ran,cov,dec,logs⟩ := obs
    have eq := (slot yes).trans hj
    refine ⟨fun _ => eq.symm ▸ target.isLt, ?_⟩
    intro rs tr os tail
    rw [history,answers,ite_eq_left yes,ite_eq_left yes,logs,eq,←ha]
    exact Reads.cons ran cov (factoryRead (asset := asset) (a := a) (target := target) hq dec) tail
  next no =>
    refine ⟨fun e => (no e).elim, ?_⟩
    intro rs tr os tail
    rw [history,answers,ite_eq_right no,ite_eq_right no,obs]
    exact tail

theorem observed {code sites j f r token peer recipient b s}
    (h : Ready code sites j f r token peer recipient b) (slot : sameFactory j f r s) :
    (r.lookup = true → s (.scalar "factory") < 2^160) ∧
    ∀ {rs tr os}, Reads f.owner rs tr os → Reads f.owner (answers r peer.val rs)
      (history r (snapshot b) s peer.val ++ tr) (b.observations ++ os) := by
  rw [h.snap]
  exact observedReads h.observed slot

/-- A single certificate now relates the selected source body, actual
    query (if any) and pricing continuation for every generated route. -/
structure Witness (raw : List Nat) (deps : Imports) (code : EVM.Bytes)
    (q : Bucket.Plan) (ts : Targets) (receiver : Nat) (hs : List Header) (rs : List Decoder)
    (hops : List Hop) (find : Nat) (sites : Sites) (query collect : Nat)
    (settlements : Settlements) (gas : Nat) : Prop extends
    Pricing raw deps code q ts receiver hs rs hops find sites query collect settlements gas where
  observed : ∀ {p}, Translation raw deps p → ∀ r ∈ hops,
    ∀ {j f token x recipient b}, Ready code sites j f r token x recipient b →
    Arguments p r (snapshot b) → ∀ s, sameFactory j f r s →
    let d := snapshot b
    (∀ {rs tr os}, Reads f.owner rs tr os → Reads f.owner (answers r x.val rs)
      (history r d s x.val ++ tr) (b.observations ++ os)) ∧
    ∀ rs, p.execute (.named r.reader.name) (ambient d) (context r d s b.env.readOnly) (answers r x.val rs) =
      run (entry r d s b.env.readOnly) (live rs (history r d s x.val) (replies r x.val))
        (r.suffix (peer r)) [.uint] [result r]

theorem Pricing.history {raw deps code q ts receiver hs rs hops find sites query collect settlements gas}
    (cert : Pricing raw deps code q ts receiver hs rs hops find sites query collect settlements gas) :
    Witness raw deps code q ts receiver hs rs hops find sites query collect settlements gas := by
  refine ⟨cert,?_⟩
  intro p src r mem j f token x recipient b ready args s slot
  obtain ⟨bound,read⟩ := observed ready slot
  exact ⟨read,cert.reduction src r mem args s b.env.readOnly x.val ready.direct bound x.isLt ready.tests⟩

end FormalEVM.IR.Auto.ServiceRouteSource
