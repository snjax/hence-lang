import Hence.DSL.Property
import Hence.IR.Auto.MigrationReaderGas
import Hence.World.Series

/-! Explain any finite series of direct calls to a verified migration proxy.
    Reuse the checked router, implementation receipts and storage map for
    each version. A successful delegate can still be discarded by its caller. -/
namespace Hence.IR.Auto.Migration.Series
open World World.Execution Proof Proof.Account
set_option maxRecDepth 2000
set_option maxHeartbeats 350000
attribute [local irreducible] run eval drive
variable {j : State} {target : Address} {r : ProxyJournal.Route} {f : Frame}

/-- The proxy withholds at least 1/64 of the available budget, then
    spends 20 on its success path. The delegate may consume its whole grant. -/
def remaining (f : Frame) := (f.gas - Reader.forwarding f.data.length) / 64 - 20

private theorem fuel (d : Proxy.Config) (j : State) (f : Frame) (o : Outcome) :
    remaining f ≤ (resume (Proxy.ticket d j f) o).env.gas - 20 := by
  have back : (resume (Proxy.ticket d j f) o).env.gas =
      Proxy.budget d j f - Proxy.grant d j f + o.gasLeft := by
    unfold Execution.resume Calls.finishCall Proxy.ticket Proxy.paused
    simp only
  rw [back]
  have bound := Reader.overhead d j f
  unfold remaining Proxy.grant Proxy.budget
  omega

/-- Appending a real call leaves all previously returned receipts intact. -/
theorem appendOne {calls : List Invocation} {j endJ : State} {receipts i o}
    (start : series calls j = some (receipts,endJ))
    (next : run (Invocation.enter i endJ) i.frame = some o) :
    series (calls ++ [i]) j = some (receipts ++ [o],o.pending) := by
  induction calls generalizing j receipts with
  | nil =>
    simp only [series,Option.some.injEq,Prod.mk.injEq] at start
    simp [series,start.2,next,← start.1]
  | cons x xs ih =>
    cases h : run (x.enter j) x.frame with
    | none => simp [series,h] at start
    | some out =>
      cases r : series xs out.pending with
      | none => simp [series,h,r] at start
      | some rest =>
        simp [series,h,r] at start
        rcases rest with ⟨rest,last⟩
        simp only at start
        rw [start.2] at r
        simp [series,h,ih r,← start.1]

/-- Only a successful relay can publish the delegate's journal and return bytes. -/
theorem committed {d : Proxy.Config} (miss : EVM.read 4 f.data ≠ Proxy.selector)
    (path : ProxyJournal.route d j f = some r) :
    let a := r.result d j f
    (a.exit.success = false ∧ a.pending = j) ∨
    ∃ child, r = .delegated child ∧ run (Proxy.ticket d j f).entry (Proxy.child d j f) = some child ∧
      child.exit.success = true ∧ a.pending = {child.pending with depth := j.depth} ∧
      a.exit = .returned (Calls.data child.exit) ∧ remaining f ≤ a.gasLeft := by
  cases r with
  | admin =>
    simp only [ProxyJournal.route,ite_eq_right miss] at path
    split at path
    · cases path
    split at path
    · cases path
    cases h : run (Proxy.ticket d j f).entry (Proxy.child d j f) with
    | none => rw [h] at path; cases path
    | some x =>
      rw [h] at path
      change (if (Calls.data x.exit).length ≤ d.width then some (.delegated x) else none) =
        some (.admin : ProxyJournal.Route) at path
      split at path <;> cases path
  | short => exact .inl ⟨rfl,rfl⟩
  | deep => simp only [ProxyJournal.Route.result,Proxy.denied]; split <;> exact .inl ⟨rfl,rfl⟩
  | delegated a =>
    have ran := (ProxyJournal.entered path).2.1
    simp only [ProxyJournal.Route.result,ProxyJournal.relay]
    split
    next ok =>
      unfold Proxy.accepted
      split
      · exact .inl ⟨rfl,rfl⟩
      refine .inr ⟨a,rfl,ran,ok,?_,rfl,fuel d j f a⟩
      change {a.finish (Proxy.paused d j f).journal with depth := j.depth} = _
      rw [World.Attempt.finish,ite_eq_left ok]
    next =>
      unfold Proxy.denied
      split <;> exact .inl ⟨rfl,rfl⟩

/-- Version bit and decoded DSL state, independent of the active layout. -/
abbrev Snap := Bool × DSL.State

variable {d : Relay} {a b : DSL.Contract} {l l' : Layout} {rt rt' : Bytes} {z : Snap} {cap : Nat}

/-- Pin every runtime across transaction resets and preserve the old
    invariant even when the active version provides more methods. -/
structure Linked (target : Address) (d : Relay) (a b : DSL.Contract)
    (l l' : Layout) (rt rt' : Bytes) (j : State) (z : Snap) : Prop where
  /-- CREATE opens a fresh transaction. The proxy restores depth after delegation. -/
  top : j.depth = 0
  ordinary : Calls.precompile target = false
  proxy : j.ledger.code target = d.runtime
  first : j.ledger.code d.first = rt
  second : j.ledger.code d.second = rt'
  original : ∀ k, k < EVM.modulus → j.ledger.state.original target k < EVM.modulus
  typed : Typed (if z.1 then b else a) (if z.1 then l' else l) z.1 (project j target)
  reads : state (if z.1 then l' else l) (project j target) = z.2
  invariant : a.invariant z.2

/-- A single ABI-decoded call with a successful DSL plan and matching return. -/
def Admits (a : DSL.Contract) (s : DSL.State) (sender : Address) (static : Bool)
    (input : EVM.Input) (exit : Exit) (t : DSL.State) : Prop :=
  ∃ m ∈ a.methods, StaticABI.Decodes m input ∧
    ∃ n trace, a.admits m.name
      {read := s, sender := sender.val, static, args := StaticABI.args m input}
      [] ⟨.success n,trace⟩ t ∧ exit = .returned (response m n)

/-- The only change of version preserves the entire logical state and can
    occur at most once. All failures restore the journal at frame entry. -/
inductive StepFor (d : Proxy.Config) (input : State → Frame → Frame) (floor : Frame → Nat) (a b : DSL.Contract) (j : State) :
    Snap → Frame → Outcome → Snap → Prop where
  | failed {z : Snap} {f : Frame} {o : Outcome} (err : o.exit.success = false) (rollback : o.pending = j) :
      StepFor d input floor a b j z f o z
  | activated {s : DSL.State} {f : Frame} {o : Outcome} (ok : o.exit.success = true)
      (hit : EVM.read 4 f.data = Proxy.selector)
      (auth : d.admin = f.sender ∧ f.value = 0) (writes : f.readOnly = false)
      (code : o.pending.ledger.code = j.ledger.code) :
      StepFor d input floor a b j (false,s) f o (true,s)
  | applied {v : Bool} {s : DSL.State} {f : Frame} {o : Outcome} {t : DSL.State}
      (ok : o.exit.success = true) (miss : EVM.read 4 f.data ≠ Proxy.selector)
      (plan : Admits (if v then b else a) s (input j f).sender (input j f).readOnly
        (Pure.input (input j f)) o.exit t)
      (bound : floor f ≤ o.gasLeft) (code : o.pending.ledger.code = j.ledger.code) :
      StepFor d input floor a b j (v,s) f o (v,t)

/-- Indexed relays still forward all bytes. Bounded relays pay the lookup
    and then charge only for the part copied into the delegate request. -/
abbrev Step (d : Proxy.Recode.Image) := StepFor d (Proxy.child d) remaining
abbrev BoundedStep (d : Relay) := StepFor d (fun _ f => f) (fun f => remaining (d.model f))

theorem Linked.ready (h : Linked f.owner d a b l l' rt rt' j z) (own : f.codeAt = f.owner) :
    WorldReady (if z.1 then b else a) (if z.1 then l' else l) d.runtime j f :=
  ⟨own.symm ▸ h.ordinary,own.symm ▸ h.proxy,h.original,h.typed.1⟩

theorem Linked.reset (h : Linked target d a b l l' rt rt' j z)
    (persist : Durable l) (persist' : Durable l') (op : Opening) :
    Linked target d a b l l' rt rt' (op.enter j) z := by
  have stable : Durable (if z.1 then l' else l) := by split <;> assumption
  have reads : state (if z.1 then l' else l) (project (op.enter j) target) = z.2 :=
    (stable.same (s := project (op.enter j) target) (t := project j target) rfl).trans h.reads
  refine ⟨rfl,h.ordinary,h.proxy,h.first,h.second,h.typed.1.1,⟨⟨h.typed.1.1,?_⟩,h.typed.2⟩,reads,h.invariant⟩
  rw [reads,← h.reads]
  exact h.typed.1.2

def Progress (d : Relay) (a b : DSL.Contract) (l l' : Layout) (rt rt' : Bytes)
    (j : State) (z : Snap) (f : Frame) :=
  ∃ o t, run j f = some o ∧ BoundedStep d a b j z f o t ∧ Linked f.owner d a b l l' rt rt' o.pending t

attribute [local irreducible] ProxyJournal.Route.result ProxyJournal.route Runtime DSL.Contract.admits DSL.Contract.invariant
private theorem childStep {o : Outcome} {start : DSL.State}
    (impl : Runtime a l rt) (ready : WorldReady a l rt j f)
    (ran : run j f = some o) (ok : o.exit.success = true)
    (owner : f.owner = target) (entry : state l (project j target) = start) :
    Admits a start f.sender f.readOnly (Pure.input f) (.returned (Calls.data o.exit)) (state l (project o.pending target)) ∧
    o.pending.ledger.code = j.ledger.code ∧
    o.pending.ledger.state.original = j.ledger.state.original := by
  obtain ⟨out,runOut,body⟩ := impl.receipt ready
  have eq := Option.some.inj (runOut.symm.trans ran)
  subst out
  subst target start
  obtain ⟨m,mem,dec,n,trace,adm,ret⟩ := impl.success ready o ran ok
  refine ⟨⟨m,mem,dec,n,trace,adm,by rw [ret]; rfl⟩,?_⟩
  rw [body.localOnly]
  exact ⟨rfl,rfl⟩

-- Project the frame before reducing it. Comparing the dependent gas and
-- address expressions by normalization is needlessly expensive here.
theorem ownChild (cfg : Proxy.Config) (journal : State) (frame : Frame) :
    (Proxy.child cfg journal frame).owner = frame.owner := by cases frame; rfl

private theorem admitted {g : Frame} {s t : DSL.State} {exit : Exit}
    (matched : BoundedABI.Matches a f g)
    (sender : g.sender = f.sender) (static : g.readOnly = f.readOnly)
    (ok : Admits a s g.sender g.readOnly (Pure.input g) exit t) :
    Admits a s f.sender f.readOnly (Pure.input f) exit t := by
  rw [sender,static] at ok
  obtain ⟨m,mem,dec,n,trace,adm,ret⟩ := ok
  have input := (matched m mem).1.mp dec
  rw [(matched m mem).2 input] at adm
  exact ⟨m,mem,input,n,trace,adm,ret⟩

private theorem call (h : Linked f.owner d a b l l' rt rt' j z)
    (impl : Runtime (if z.1 then b else a) (if z.1 then l' else l) (if z.1 then rt' else rt))
    (serves : Relay.Serves d z.1 (if z.1 then b else a) (if z.1 then l' else l) (if z.1 then rt' else rt))
    (keep : Retention.KeepsBehavior a b) (own : f.codeAt = f.owner)
    (miss : EVM.read 4 f.data ≠ Proxy.selector) : Progress d a b l l' rt rt' j z f := by
  have image : j.ledger.code (if z.1 then d.second else d.first) = (if z.1 then rt' else rt) := by
    split
    · exact h.second
    · exact h.first
  obtain ⟨r,path,ran,typed,child,_,reads,matched,hit⟩ :=
    Relay.route (d := d) (j := j) (f := f) serves (h.ready (f := f) own) h.typed image miss
  rcases committed (d := d) hit path with ⟨bad,rollback⟩ | ⟨o,_,exec,success,post,ok,bound⟩
  · refine ⟨_,z,ran,.failed bad rollback,?_⟩; rw [rollback]; exact h
  obtain ⟨history,code,origin⟩ := childStep (start := z.2) (target := f.owner)
    (j := (Proxy.ticket d j (d.model f)).entry) (f := Proxy.child d j (d.model f)) (o := o)
    impl child exec success (ownChild d j (d.model f)) (reads.trans h.reads)
  let u := state (if z.1 then l' else l) (project o.pending f.owner)
  have finish : state (if z.1 then l' else l) (project (r.result d j (d.model f)).pending f.owner) = u :=
    congrArg (state (if z.1 then l' else l)) (by rw [post]; rfl)
  have inv : (if z.1 then b else a).invariant u :=
    Eq.mp (congrArg (if z.1 then b else a).invariant finish) typed.1.2
  have saved : a.invariant u := by
    split at inv
    · exact keep.invariant _ inv
    · exact inv
  have applied : BoundedStep d a b j z f (r.result d j (d.model f)) (z.1,u) :=
    .applied (v := z.1) (s := z.2) (t := u) (by rw [ok]; rfl) miss
      (by
        rw [ok]
        refine admitted matched ?_ ?_ history
        all_goals unfold Proxy.child; rfl) bound (by rw [post]; exact code)
  refine ⟨r.result d j (d.model f),(z.1,u),ran,
    applied,?_,h.ordinary,?_,?_,?_,?_,typed,finish,saved⟩
  · rw [post]; exact h.top
  · rw [post]; dsimp only; rw [code]; exact h.proxy
  · rw [post]; dsimp only; rw [code]; exact h.first
  · rw [post]; dsimp only; rw [code]; exact h.second
  · rw [post]; dsimp only; rw [origin]; exact h.original

private theorem reject (h : Linked f.owner d a b l l' rt rt' j z)
    (denied : Gate.Tariff j f 2195 true [] (project j f.owner)) :
    Progress d a b l l' rt rt' j z f := by
  obtain ⟨_,_,_,_,ran⟩ := denied.current
  rw [patch_project] at ran
  split at ran <;> exact ⟨_,z,ran,.failed rfl rfl,h⟩

private theorem admin {s : DSL.State} (h : Linked f.owner d a b l l' rt rt' j (false,s))
    (protocol : Relay.Protocol d cap a l rt b l' rt')
    (retain : ∀ s t, RetainedAcross a l b l' s t → state l' t = state l s)
    (own : f.codeAt = f.owner) (hit : EVM.read 4 f.data = Proxy.selector) :
    Progress d a b l l' rt rt' j (false,s) f := by
  have ready := h.ready (f := f) own
  by_cases auth : d.admin = f.sender ∧ f.value = 0
  · have exec := protocol.activate j f ready h.typed hit auth.1 auth.2
    cases ro : f.readOnly with
    | true =>
      rw [ite_eq_left ro] at exec
      exact ⟨⟨j,.exception,0,[]⟩,_,exec f.gas,.failed rfl rfl,h⟩
    | false =>
      rw [ite_eq_right (by simp [ro])] at exec
      obtain ⟨t,tariff,typed,retained,_⟩ := exec
      obtain ⟨_,_,_,_,ran⟩ := tariff.current
      split at ran
      · exact ⟨_,_,ran,.failed rfl rfl,h⟩
      refine ⟨_,(true,s),ran,.activated rfl hit auth ro rfl,h.top,h.ordinary,h.proxy,h.first,h.second,h.original,?_,?_,h.invariant⟩
      · dsimp only; rw [project_patch]; exact typed
      · dsimp only; rw [project_patch]; exact (retain _ _ retained).trans h.reads
  · exact reject h (protocol.reject j f ready hit auth)

theorem one (h : Linked f.owner d a b l l' rt rt' j z) (own : f.codeAt = f.owner)
    (protocol : Relay.Protocol d cap a l rt b l' rt') (keep : Retention.KeepsBehavior a b)
    (before : Runtime a l rt) (after : Runtime b l' rt')
    (retain : ∀ s t, RetainedAcross a l b l' s t → state l' t = state l s) :
    Progress d a b l l' rt rt' j z f := by
  rcases z with ⟨(_|_),s⟩
  · by_cases hit : EVM.read 4 f.data = Proxy.selector
    · exact admin h protocol retain own hit
    · exact call h before protocol.before keep own hit
  · by_cases hit : EVM.read 4 f.data = Proxy.selector
    · exact reject h (protocol.retry j f (h.ready (f := f) own) h.typed hit)
    · exact call h after protocol.after keep own hit

/-- Discharge the storage and code premise of the funded-method theorem at
    any point in an explained history. -/
theorem Linked.live (h : Linked target d a b l l' rt rt' j z) :
    Live d (if z.1 then b else a) (if z.1 then l' else l)
      (if z.1 then rt' else rt) z.1 j target := by
  refine ⟨h.proxy,?_,h.typed,h.original⟩
  split
  · exact h.second
  · exact h.first

/-- No unsupported execution, every receipt explained from its predecessor. -/
def History (target : Address) (d : Relay) (a b : DSL.Contract)
    (l l' : Layout) (rt rt' : Bytes) (j : State) (calls : List Invocation) :=
  ∃ receipts final last, series calls j = some (receipts,final) ∧
    World.Execution.Explains (Linked target d a b l l' rt rt') (BoundedStep d a b)
      calls j (false,state l (project j target)) receipts final last ∧
    Linked target d a b l l' rt rt' final last

theorem histories {sender} (protocol : Relay.Protocol d cap a l rt b l' rt')
    (keep : Retention.KeepsBehavior a b) (before : Runtime a l rt) (after : Runtime b l' rt')
    (persist : Durable l) (persist' : Durable l')
    (retain : ∀ s t, RetainedAcross a l b l' s t → state l' t = state l s)
    (start : Relay.Installed d a l rt rt' sender target j) (top : j.depth = 0)
    (calls : List Invocation) (ok : ∀ i ∈ calls, i.frame.owner = target ∧ i.frame.codeAt = target) :
    History target d a b l l' rt rt' j calls := by
  have first := start.ready ⟨target,target,sender,0,[],0,false⟩ rfl rfl
  refine explainSeries (allowed := fun f => f.owner = target ∧ f.codeAt = target)
    (fun h op => h.reset persist persist' op) ?_
    ⟨top,first.ordinary,start.proxy,start.first,start.second,first.original,start.active,rfl,start.active.1.2⟩ ok
  intro j z f h allowed
  obtain ⟨rfl,own⟩ := allowed
  exact one h own protocol keep before after retain

/-- Lift a common reflexive, transitive property of the two source models
    across all successful methods, failures, transaction resets and activation. -/
theorem tracked {cfg input floor} {calls receipts final last} {L : State → Snap → Prop}
    (path : World.Execution.Explains L (StepFor cfg input floor a b)
      calls j z receipts final last)
    {P : DSL.State → DSL.State → Prop}
    (refl : ∀ s, P s s) (trans : ∀ s t u, P s t → P t u → P s u)
    (before : ∀ s t, DSL.Property.History a s t → P s t)
    (after : ∀ s t, DSL.Property.History b s t → P s t) :
    P z.2 last.2 := by
  induction path with
  | nil => exact refl _
  | cons _ _ _ step _ ih =>
    refine trans _ _ _ ?_ ih
    cases step with
    | failed | activated => exact refl _
    | applied _ _ plan _ _ =>
      obtain ⟨m,_,_,n,trace,adm,_⟩ := plan
      split at adm
      · exact after _ _ (.next .nil adm)
      · exact before _ _ (.next .nil adm)

/-- A measure proved monotone in both source models remains monotone across
    the entire series, including an optional change of implementation. -/
theorem ordered {cfg input floor} {calls receipts final last} {L : State → Snap → Prop}
    (path : World.Execution.Explains L (StepFor cfg input floor a b)
      calls j z receipts final last)
    {e : DSL.Expr} {ord : DSL.Property.Order}
    (total : ∀ s, DSL.Property.Ordered e s s ord)
    (before : DSL.Property.Monotone a e ord) (after : DSL.Property.Monotone b e ord) :
    DSL.Property.Ordered e z.2 last.2 ord :=
  tracked path (P := fun s t => DSL.Property.Ordered e s t ord)
    total (fun _ _ _ => DSL.Property.Ordered.trans)
    (fun _ _ => DSL.Property.History.ordered total before)
    (fun _ _ => DSL.Property.History.ordered total after)

end Hence.IR.Auto.Migration.Series
