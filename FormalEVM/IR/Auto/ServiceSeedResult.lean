import FormalEVM.IR.Auto.ServiceLPResult

/-! Invert the first issue, recording the real registry call before the payment
    history. A successful settlement commits the seed shares in the LP model. -/
namespace FormalEVM.IR.Auto.ServiceSeedResult
open EVM World.Execution ServiceSeed ServiceLPResult
open World hiding Bytes
open ServicePaymentResult (Open)
set_option maxRecDepth 14000

variable {raw : List Nat} {deps : DSL.Service.Imports} {code : Bytes} {seed : Site}
  {perform gas removed bad : Nat} {j : State} {p q : Process} {token target : Address}
  {o a : Outcome} {st : DSL.State} {live : LP.Scope}

/-- The observations preceding the first payment include the entire static
    call, including any nested calls, with a reply naming the current pool. -/
structure Registry (p : Process) (seed : Site) (target token : Address) (q : Process) : Prop where
  owner : q.env.owner = p.env.owner
  sender : q.env.sender = p.env.sender
  frame : q.env = {p.env with gas := q.env.gas}
  snap : snapshot q = snapshot p
  same : (book q).current = (book p).current
  img : image q = image p
  busy : Gate.locked q.journal q.env.owner
  rw : q.env.readOnly = false
  receipt :
    let r := registryCall p seed token
    let f := StaticRead.child r target (Exchange.Factory.query token)
    ∃ a, run (StaticRead.entry r target) f = some a ∧
      StaticRead.answer a.exit = some p.env.owner.val ∧
      q.observations = p.observations ++ (⟨.staticCall,f,a.exit,a.gasLeft⟩ :: a.observed)

theorem Registry.history (r : Registry p seed target token q)
    (h : Certificate code bad seed) (img : image p = code) (direct : p.env.codeAt = p.env.owner) :
    let b := registryCall p seed token
    let f := StaticRead.child b target (Exchange.Factory.query token)
    Market.Request.Binds b (Exchange.Factory.request target token) f ∧
    ∃ a, run (StaticRead.entry b target) f = some a ∧
      Gate.Covered p.env.owner (StaticRead.entry b target) f a ∧
      StaticRead.answer a.exit = some p.env.owner.val ∧
      q.observations = p.observations ++ (⟨.staticCall,f,a.exit,a.gasLeft⟩ :: a.observed) := by
  obtain ⟨a,ran,dec,obs⟩ := r.receipt
  exact ⟨request p seed target token,a,ran,h.blocked (asset:=token) (target:=target)
    img direct ran,dec,obs⟩

private theorem snap_eq (frame : q.env = {p.env with gas := q.env.gas})
    (same : q.journal.ledger = p.journal.ledger) : snapshot q = snapshot p := by
  unfold snapshot
  rw [frame,same]
  rfl

private theorem afterLookup {r : Process} (n : Nat)
    (ran : run (StaticRead.entry r target)
      (StaticRead.child r target (Exchange.Factory.query token)) = some a) :
    let t := StaticRead.finish r target (Exchange.Factory.query token) [seed.registry] a
    let u := Gate.back t seed.registry [n] 65
    u.env.owner = r.env.owner ∧ u.env.sender = r.env.sender ∧
    u.env = {r.env with gas := u.env.gas} ∧ snapshot u = snapshot r ∧
    u.env.readOnly = r.env.readOnly ∧
    u.observations = r.observations ++ (⟨.staticCall,StaticRead.child r target
      (Exchange.Factory.query token),a.exit,a.gasLeft⟩ :: a.observed) := by
  intro t u
  have same : u.journal.ledger = r.journal.ledger := StaticRead.ledger ran [seed.registry]
  exact ⟨rfl,rfl,rfl,snap_eq (p:=r) (q:=u) rfl same,rfl,rfl⟩

private theorem beforeLookup (p : Process) (seed : Site) (token : Address) :
    let r := registryCall p seed token
    (∀ g, {r.env with gas := g} = {p.env with gas := g}) ∧
      snapshot r = snapshot p ∧ r.observations = p.observations := by
  simp only [registryCall,Market.Find.readyAt,finding,Gate.acquire,Gate.write,next,
    applyStorage,snapshot,Pure.input,patch,writeTransient,and_self,forall_const]

private theorem witnessed (rw : p.env.readOnly = false)
    (ran : let r := registryCall p seed token
      run (StaticRead.entry r target) (StaticRead.child r target (Exchange.Factory.query token)) = some a)
    (dec : StaticRead.answer a.exit = some p.env.owner.val) :
    let r := registryCall p seed token
    Registry p seed target token (Gate.back
      (StaticRead.finish r target (Exchange.Factory.query token) [seed.registry] a)
      seed.registry [p.env.owner.val] 65) := by
  obtain ⟨img,keep,_,busy,_⟩ := ServiceSeed.response (p:=p) (asset:=token) (target:=target)
    seed p.env.owner.val ran
  obtain ⟨owner,sender,frame,snap,mode,obs⟩ := afterLookup (seed:=seed)
    (r:=registryCall p seed token) p.env.owner.val ran
  obtain ⟨env,pre,seen⟩ := beforeLookup p seed token
  have own := congrArg World.Frame.owner (env 0)
  have who := congrArg World.Frame.sender (env 0)
  have mutable := congrArg World.Frame.readOnly (env 0)
  refine ⟨owner.trans own,
    sender.trans who,frame.trans (env _),snap.trans pre,
    keep,img,busy,mode.trans (mutable.trans rw),a,ran,dec,?_⟩
  rw [obs,seen]

private theorem funded {cost : Nat} {k : Option Outcome}
    (eq : low j p cost k = some o) (ok : o.exit.success = true) : k = some o := by
  unfold low at eq
  prune_failures eq with ok
  exact eq

private theorem reply_success {k : Process → Option Outcome} {n : Nat}
    (eq : reply j p seed n k = some o) (ok : o.exit.success = true) :
    p.env.owner.val = n ∧ k (collecting (minting p seed) seed) = some o := by
  unfold reply at eq
  dsimp only at eq
  split at eq
  next yes => exact ⟨yes,funded (funded eq ok) ok⟩
  · exact (impossibleRejection eq ok).elim

private theorem invoke_success {k : Process → Option Outcome}
    (eq : invoke j p target token seed k = some o) (ok : o.exit.success = true) :
    ∃ a, run (StaticRead.entry p target) (StaticRead.child p target (Exchange.Factory.query token)) = some a ∧
      StaticRead.answer a.exit = some p.env.owner.val ∧
      let b := StaticRead.finish p target (Exchange.Factory.query token) [seed.registry] a
      let u := Gate.back b seed.registry [p.env.owner.val] 65
      k (collecting (minting u seed) seed) = some o := by
  unfold invoke at eq
  split at eq
  · exact (impossibleExit eq ok rfl).elim
  split at eq
  · exact (impossibleRejection eq ok).elim
  obtain ⟨a,ran,eq⟩ := Option.bind_eq_some_iff.mp eq
  dsimp only at eq
  split at eq
  · exact (impossibleRejection eq ok).elim
  next n dec =>
    obtain ⟨self,paid⟩ := reply_success (funded eq ok) ok
    change p.env.owner.val = n at self
    subst n
    exact ⟨a,ran,dec,paid⟩

theorem outcome_success {k : Process → Option Outcome}
    (eq : outcome j p seed target token k = some o) (ok : o.exit.success = true) :
    ∃ q, Registry p seed target token q ∧ k (collecting (minting q seed) seed) = some o := by
  unfold outcome at eq
  split at eq
  · exact (impossibleExit eq ok rfl).elim
  next rw =>
    obtain ⟨a,ran,dec,paid⟩ := invoke_success (funded (funded eq ok) ok) ok
    exact ⟨_,witnessed (p:=p) (seed:=seed) (target:=target) (token:=token)
      (Bool.eq_false_iff.mpr rw) ran dec,paid⟩

/-- The first SSTORE pair establishes the mint. The settlement rule supplies
    the exact token receipt and preserves these storage cells across payment. -/
private theorem mintPaid {tokens units : Nat}
    (s : Settlements raw deps code perform gas seed.issued removed)
    (h : Open code q) (rep : Exchange.Represents live (book q) st)
    (valid : DSL.Exchange.Valid st) (empty : DSL.LP.supply st = 0)
    (cash : (snapshot q).balance = units) (fit : units < modulus)
    (asset : DSL.Exchange.token st = token.val) (bound : tokens < modulus)
    (eq : ServiceCharge.outcome j (collecting (minting q seed) seed) perform gas seed.issued
      tokens token [tokens,units] (ServiceLiquidityLogs.issueResult raw deps code seed.issued
        tokens units j) = some o) (ok : o.exit.success = true) :
    Issued raw deps q o st tokens units (Committed live (DSL.LP.mint st q.env.sender.val units)) := by
  subst units
  let b := collecting (minting q seed) seed
  have ready : Open code b := ⟨h.img,h.direct,h.busy,h.rw⟩
  obtain ⟨src,result,free,same,receipt⟩ := s.issuance ready asset bound eq ok
  let t := Market.Liquidity.fresh (book q) (World.Execution.context q.journal q.env) (snapshot q).balance
  change (project o.pending q.env.owner).current =
    (project (patch q.journal q.env.owner t) q.env.owner).current at same
  rw [project_patch] at same
  have post := Market.Liquidity.fresh_rep (e:=World.Execution.context q.journal q.env)
    rep valid q.env.sender.isLt empty (snapshot q).balance
  have v := valid.mint (n:=(snapshot q).balance) q.env.sender.val (by
    rw [empty,Nat.zero_add]
    exact fit)
  exact ⟨src,result,free,⟨post.same same,v,v.pre⟩,receipt⟩

theorem success (s : Settlements raw deps code perform gas seed.issued removed)
    (img : image p = code) (direct : p.env.codeAt = p.env.owner)
    (rep : Exchange.Represents live (project p.journal p.env.owner) st)
    (valid : DSL.Exchange.Valid st) (empty : DSL.LP.supply st = 0)
    (fit : (snapshot p).balance < modulus) (asset : DSL.Exchange.token st = token.val)
    (eq : ServiceFirstIssue.result raw deps code seed perform gas j p target token = some o)
    (ok : o.exit.success = true) :
    ∃ q, Registry p seed target token q ∧ Issued raw deps q o st
      (amount (Pure.input p.env)) (snapshot p).balance
      (Committed live (DSL.LP.mint st p.env.sender.val (snapshot p).balance)) := by
  unfold ServiceFirstIssue.result at eq
  dsimp only at eq
  obtain ⟨q,r,paid⟩ := outcome_success eq ok
  have h : Open code q := ⟨r.img.trans img,by rw [r.frame]; exact direct,r.busy,r.rw⟩
  refine ⟨q,r,?_⟩
  rw [← r.sender]
  exact mintPaid (seed:=seed) s h (rep.same r.same) valid empty
    (congrArg Snapshot.balance r.snap) fit asset (read_lt 32 _) paid ok

end FormalEVM.IR.Auto.ServiceSeedResult
