import Hence.IR.Auto.Relation.MigrationCalls
import Hence.IR.Auto.MigrationHistory

/-! The generic migration history rule also applies to contracts with an indexed
    table. A committed delegate is interpreted using the active table decoder.
    Rejected entries, failed children and failures in the relay all leave the
    same snapshot available for the next invocation. -/
namespace Hence.IR.Auto.Relation.Series
open World World.Execution Proof Proof.Account Migration.Series
attribute [local irreducible] run eval drive DSL.Contract.admits
set_option maxHeartbeats 350000
set_option maxRecDepth 3000

variable {d : Migration.Relay} {j : State} {target : Address} {f : World.Frame} {o : Outcome}
  {a b : DSL.Contract} {l l' : Layout} {name : String} {cap : Nat} {F : EVM.Storage.State → EVM.Storage.State → DSL.State → Prop}

private theorem revertReceipt {fee data t}
    (path : Gate.Tariff j f fee true data t) (exec : run j f = some o)
    (ok : o.exit.success = true) : False := by
  obtain ⟨_,_,_,_,out⟩ := path.current
  have eq := Option.some.inj (exec.symm.trans out)
  split at eq <;> subst o <;> contradiction

/-- Both the table-only and combined scalar/bank write policies give the
    same connection to a source method when the delegate succeeds. -/
theorem admitted (spec : WorldSpecWith F a l name cap j f) (exec : run j f = some o)
    (ok : o.exit.success = true) :
    Admits a (decode l name (project j f.owner)) f.sender f.readOnly (Pure.input f)
      (.returned (Calls.data o.exit)) (decode l name (project o.pending f.owner)) ∧
      o.pending.ledger.code = j.ledger.code ∧ o.pending.ledger.state.original = j.ledger.state.original := by
  rcases spec with ⟨_,bad⟩ | ⟨m,mem,hit,_,⟨r,t,_,⟨trace,plan,_⟩,_,path,_⟩ | ⟨_,_,_,_,_,_,_,bad⟩⟩
  · exact (revertReceipt bad exec ok).elim
  · cases r with
    | failure err =>
      cases err with
      | empty => exact (revertReceipt path.2.choose_spec exec ok).elim
      | typed n args =>
        obtain ⟨_,_,_,_,_,bad⟩ := path
        exact (revertReceipt bad exec ok).elim
      | staticViolation =>
        cases Option.some.inj (exec.symm.trans (path.2.2 f.gas))
        contradiction
    | success n =>
      obtain ⟨_,_,_,paid⟩ := path
      obtain ⟨_,_,_,_,out⟩ := paid.current
      have eq := Option.some.inj (exec.symm.trans out)
      split at eq
      · subst o; contradiction
      subst o
      rw [show project (patch j f.owner t) f.owner = t from project_patch ..]
      exact ⟨⟨m,mem,hit,n,trace,plan,rfl⟩,rfl,rfl⟩
  · exact (revertReceipt bad exec ok).elim

variable {rt rt' : Bytes} {z : Snap}
private theorem serves {factory raw admin first second v}
    (h : DelegatesWith factory F raw l name cap v rt d.runtime admin first second d.table)
    (cfg : d.toConfig = ⟨admin,first,second,true⟩)
    (src : Version.decoded factory raw = some ⟨a,[]⟩) :
    Routes d d.table a l name cap v rt d.runtime F := by
  obtain ⟨a',reads,_,_,go⟩ := h
  rw [src] at reads
  cases reads
  rw [← cfg] at go
  exact go

/-- Track both implementations, the current epoch and the source state
    (including unused registry capacity) at every invocation boundary. -/
structure Linked (target : Address) (d : Migration.Relay) (a b : DSL.Contract)
    (l l' : Layout) (name : String) (cap : Nat) (rt rt' : Bytes) (j : State) (z : Snap) : Prop where
  ordinary : Calls.precompile target = false
  proxy : j.ledger.code target = d.runtime
  first : j.ledger.code d.first = rt
  second : j.ledger.code d.second = rt'
  original : ∀ k, k < EVM.modulus → j.ledger.state.original target k < EVM.modulus
  typed : Epoch (if z.1 then b else a) (if z.1 then l' else l) name cap z.1 (project j target)
  reads : decode (if z.1 then l' else l) name (project j target) = z.2
  invariant : a.invariant z.2

theorem Linked.ready (h : Linked f.owner d a b l l' name cap rt rt' j z) (own : f.codeAt = f.owner) :
    WorldReady (if z.1 then b else a) (if z.1 then l' else l) d.runtime j f :=
  ⟨own.symm ▸ h.ordinary,own.symm ▸ h.proxy,h.original,h.typed.1.ordinary⟩

theorem Linked.reset (h : Linked target d a b l l' name cap rt rt' j z)
    (persist : Durable l) (persist' : Durable l') (op : Opening) :
    Linked target d a b l l' name cap rt rt' (op.enter j) z := by
  have stable : Durable (if z.1 then l' else l) := by split <;> assumption
  obtain ⟨read,ok⟩ := h.typed.1.same (t := project (op.enter j) target) rfl
    (stable.same (s := project (op.enter j) target) (t := project j target) rfl)
  exact ⟨h.ordinary,h.proxy,h.first,h.second,h.typed.1.ordinary.1,⟨ok,h.typed.2⟩,read.trans h.reads,h.invariant⟩

def Progress (d : Migration.Relay) (a b : DSL.Contract) (l l' : Layout)
    (name : String) (cap : Nat) (rt rt' : Bytes) (j : State) (z : Snap) (f : World.Frame) :=
  ∃ o t, run j f = some o ∧ BoundedStep d a b j z f o t ∧ Linked f.owner d a b l l' name cap rt rt' o.pending t

private theorem call (h : Linked f.owner d a b l l' name cap rt rt' j z)
    (forwards : Routes d d.table (if z.1 then b else a) (if z.1 then l' else l) name cap z.1 (if z.1 then rt' else rt) d.runtime F)
    (keep : Retention.KeepsBehavior a b) (own : f.codeAt = f.owner)
    (miss : EVM.read 4 f.data ≠ Proxy.selector) : Progress d a b l l' name cap rt rt' j z f := by
  have image : j.ledger.code (if z.1 then d.second else d.first) = (if z.1 then rt' else rt) := by
    split
    · exact h.second
    · exact h.first
  obtain ⟨r,path,ran,typed,child,current,reads,matched,hit,_,step⟩ := forwards j f (h.ready (f := f) own) h.typed image miss
  rcases committed (d := d) hit path with ⟨bad,rollback⟩ | ⟨o,del,exec,success,post,ok,bound⟩
  · refine ⟨_,z,ran,.failed bad rollback,?_⟩; rw [rollback]; exact h

  obtain ⟨history,code,origin⟩ := admitted (step _ del).2.1 exec success
  rw [ownChild d j (d.model f),show (d.model f).owner = f.owner from rfl,
    (h.typed.1.same current reads).1,h.reads] at history
  let u := decode (if z.1 then l' else l) name (project o.pending f.owner)
  have finish : decode (if z.1 then l' else l) name (project (r.result d j (d.model f)).pending f.owner) = u :=
    congrArg (decode (if z.1 then l' else l) name) (by rw [post]; rfl)
  have inv : (if z.1 then b else a).invariant u :=
    Eq.mp (congrArg (if z.1 then b else a).invariant finish) typed.1.invariant
  have saved : a.invariant u := by
    split at inv
    · exact keep.invariant _ inv
    · exact inv
  have applied : BoundedStep d a b j z f (r.result d j (d.model f)) (z.1,u) :=
    .applied (v := z.1) (s := z.2) (t := u) (by rw [ok]; rfl) miss
      (by
        rw [ok]
        refine Migration.Series.admitted matched ?_ ?_ history
        all_goals unfold Proxy.child; rfl) bound (by rw [post]; exact code)
  refine ⟨r.result d j (d.model f),(z.1,u),ran,
    applied,h.ordinary,?_,?_,?_,?_,typed,finish,saved⟩
  · rw [post]; dsimp only; rw [code]; exact h.proxy
  · rw [post]; dsimp only; rw [code]; exact h.first
  · rw [post]; dsimp only; rw [code]; exact h.second
  · rw [post]; dsimp only; rw [origin]; exact h.original

private theorem reject (h : Linked f.owner d a b l l' name cap rt rt' j z)
    (denied : Gate.Tariff j f 2195 true [] (project j f.owner)) :
    Progress d a b l l' name cap rt rt' j z f := by
  obtain ⟨_,_,_,_,ran⟩ := denied.current
  rw [patch_project] at ran
  split at ran <;> exact ⟨_,z,ran,.failed rfl rfl,h⟩

private theorem admin {s : DSL.State} {p gas}
    (h : Linked f.owner d a b l l' name cap rt rt' j (false,s))
    (guard : Migration.Admin.check d (some d.table) d.runtime = true)
    (exec : Migration.ActivatesAt p l d d.runtime gas)
    (retain : Retains a b l l' name cap cap p)
    (own : f.codeAt = f.owner) (hit : EVM.read 4 f.data = Proxy.selector) :
    Progress d a b l l' name cap rt rt' j (false,s) f := by
  have ready := h.ready (f := f) own
  by_cases auth : d.admin = f.sender ∧ f.value = 0
  · have bounds := retain _ h.typed.1 (fun _ _ le lt => False.elim (Nat.not_lt_of_le lt le))
    have out := exec _ ready.good.1 bounds.1 (Pure.input f) (World.Execution.context j f) hit
      ⟨congrArg Fin.val auth.1,auth.2,h.typed.2⟩
    rw [show (World.Execution.context j f).static = f.readOnly from rfl] at out
    cases ro : f.readOnly with
    | true =>
      rw [ite_eq_left ro] at out
      exact ⟨⟨j,.exception,0,[]⟩,_,localException (f := f) ready.ordinary ready.installed (out f.gas),.failed rfl rfl,h⟩
    | false =>
      rw [ite_eq_right (by simp [ro])] at out
      obtain ⟨t,path,changed⟩ := out
      obtain ⟨tag,_,_,kept,ok⟩ := bounds.2 t (World.Execution.context j f) changed
      obtain ⟨_,_,_,_,ran⟩ := (ready.tariff path).current
      split at ran
      · exact ⟨_,_,ran,.failed rfl rfl,h⟩
      refine ⟨_,(true,s),ran,.activated rfl hit auth ro rfl,h.ordinary,h.proxy,h.first,h.second,h.original,?_,?_,h.invariant⟩
      · dsimp only; rw [project_patch]; exact ⟨ok,tag⟩
      · dsimp only; rw [project_patch]; exact kept.trans h.reads
  · exact reject h (Migration.Admin.denied guard ready hit fun bad => auth ⟨bad.1,bad.2.1⟩)

/-- The initial premises are the postconditions of Begins and BeginsBatch.
    Every finite list of direct invocations has one receipt per invocation,
    and an explanation from the previous state using Migration.Series.BoundedStep. -/
def Sequences (raw next : List Nat) (factoryA factoryB : Bool) (l r : Layout)
    (name : String) (cap : Nat) (rt rt' proxy : Bytes) (admin first second : Address) (t : ProxyWidths.Table) :=
  ∃ (d : Migration.Relay) (a b : DSL.Contract),
    d.runtime = proxy ∧ d.table = t ∧ d.toConfig = ⟨admin,first,second,true⟩ ∧
    Version.decoded factoryA raw = some ⟨a,[]⟩ ∧ Version.decoded factoryB next = some ⟨b,[]⟩ ∧
    ∀ (j : State) target, j.ledger.code first = rt → j.ledger.code second = rt' →
      Epoch a l name cap false (project j target) →
      (∀ f : World.Frame, f.owner = target → f.codeAt = target → WorldReady a l proxy j f) →
      ∀ (calls : List Invocation), (∀ i ∈ calls, i.frame.owner = target ∧ i.frame.codeAt = target) →
      ∃ receipts final last, series calls j = some (receipts,final) ∧
        World.Execution.Explains (Linked target d a b l r name cap rt rt') (BoundedStep d a b)
          calls j (false,decode l name (project j target)) receipts final last ∧
        Linked target d a b l r name cap rt rt' final last

/-- Both Auto packages use the same full-capacity table. The premises do
    not select a particular constructor, application or write policy. -/
theorem sequences {raw next factoryA factoryB p fee t slotA slotB G r proxy admin first second}
    (v : Upgrade proxy admin first second fee l r p name cap cap factoryA factoryB raw next t slotA slotB)
    (earlier : DelegatesWith factoryA F raw l name cap false rt proxy admin first second t)
    (later : DelegatesWith factoryB G next r name cap true rt' proxy admin first second t)
    (stable : Durable l) (stable' : Durable r) :
    Sequences raw next factoryA factoryB l r name cap rt rt' proxy admin first second t := by
  obtain ⟨d,a,b,rfl,cfg,⟨rfl,_,guard⟩,left,right,_,keep,_,_,_,_,_,_,_,_,_,_,_,exec,_,retain⟩ := v
  have old := serves (d := d) earlier cfg left.1
  have next := serves (d := d) later cfg right.1
  refine ⟨d,a,b,rfl,rfl,cfg,left.1,right.1,?_⟩
  intro j target fst snd init ready calls ok
  have start := ready ⟨target,target,target,0,[],0,false⟩ rfl rfl
  refine explainSeries (allowed := fun f => f.owner = target ∧ f.codeAt = target)
    (fun h op => h.reset stable stable' op) ?_
    ⟨start.ordinary,start.installed,?_,?_,start.original,init,rfl,init.1.invariant⟩ ok
  · intro j z f h allowed
    obtain ⟨rfl,own⟩ := allowed
    rcases z with ⟨(_|_),s⟩
    · by_cases hit : EVM.read 4 f.data = Proxy.selector
      · exact Series.admin h guard exec retain own hit
      · exact call h old keep own hit
    · by_cases hit : EVM.read 4 f.data = Proxy.selector
      · exact reject h (Migration.Admin.denied guard (h.ready (f := f) own) hit fun bad =>
          Nat.one_ne_zero (h.typed.2.symm.trans bad.2.2))
      · exact call h next keep own hit
  · rw [show d.first = first from congrArg Proxy.Config.first cfg]; exact fst
  · rw [show d.second = second from congrArg Proxy.Config.second cfg]; exact snd

end Hence.IR.Auto.Relation.Series
