import Hence.IR.Auto.MigrationRights
import Hence.Proof.Bundle.Launch

/-! Install every supplied reader after the two implementations and their proxy.
    After any finite history of calls to these readers and the proxy, the
    original DSL suffices to predict the next funded result. -/
namespace Hence.Proof.StaticForward
open World World.Execution LibraryClient DSL.StaticForward
set_option maxRecDepth 5000
attribute [local irreducible] run eval drive

theorem Refines.restored {s a j f actual out}
    (h : Refines s a j f actual) (ran : run j actual = some out) :
    out.pending.depth = j.depth := by
  have rejected (gas fee seen) : (refuse j gas fee seen).pending.depth = j.depth := by
    unfold refuse
    split <;> rfl
  rw [h.cost,result] at ran
  split at ran
  · dsimp only at ran
    split at ran
    · cases ran; rfl
    · split at ran
      · cases ran; exact rejected _ _ _
      · obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ran
        unfold afterChild
        dsimp only
        unfold OracleClient.finish
        split
        · split <;> rfl
        · exact rejected _ _ _
  · cases ran; exact rejected _ _ _

end Hence.Proof.StaticForward

namespace Hence.IR.Auto.Migration
open World World.Execution Proof Proof.Account
open DSL.ViewRouter DSL.StaticForward Proof.ViewRouter
open Proof.StaticForward (ctx remote)
set_option maxRecDepth 5000
attribute [local irreducible] run eval drive

/-- Successful replies remain justified by the original specification
    even on a changed layout. No gas or well-formed-input premise. -/
def Reader.Answer (r : Reader) (target : Address) (original active : DSL.Contract) (l : Layout)
    (j : State) (f : Frame) (o : Outcome) :=
  ∀ data, o.exit = .returned data →
    ∃ s, Eligible (description r.source) f s ∧
      let q := charged (description r.source) f
      let t := remote s.arity target j q
      ∃ n, n < 2^256 ∧ data = EVM.write 32 n ∧
        Peer.Reply active l s.method t.entry t.child (ctx s q).args n ∧
        Peer.Reply original l s.method t.entry t.child (ctx s q).args n

theorem Reader.restore {target r d a b l l' rt rt' j z}
    (valid : Reader.Checked r target a b)
    (linked : Series.Linked target d a b l l' rt rt' j z)
    (old : Reads r target d false a a l rt) (next : Reads r target d true b a l' rt')
    (f : Frame) (native : Calls.precompile f.codeAt = false)
    (code : j.ledger.code f.codeAt = r.code) :
    ∃ o, run j f = some o ∧ o.pending.ledger = j.ledger ∧ o.pending.depth = j.depth ∧
      (∀ ev ∈ o.observed, ev.frame.readOnly = true) ∧
      r.Answer target a (if z.1 then b else a) (if z.1 then l' else l) j f o := by
  by_cases eligible : Surface.Single ((description r.source).contract target.val) (Pure.input f)
  · obtain ⟨s,hit⟩ := (valid.client.dispatch _).mp eligible
    have reads : Reads r target d z.1 (if z.1 then b else a) a
        (if z.1 then l' else l) (if z.1 then rt' else rt) := by
      cases z.1
      · exact old
      · exact next
    have ⟨ref,proof⟩ := reads j f s native code hit
    obtain ⟨o,ran⟩ := (proof linked.live).1
    have ⟨same,nested⟩ := ref.isolated ran
    exact ⟨o,ran,same,ref.restored ran,nested,
      fun data ret => ⟨s,hit,(proof linked.live).2 o data ran ret⟩⟩
  · rcases valid.client.closed j f native code eligible with bad|⟨_,_,bad⟩
    all_goals exact ⟨_,bad,rfl,rfl,by simp,by simp [Answer]⟩

def Reader.job (site : Address) (r : Reader) : Bundle.Item :=
  ⟨site,r.init,r.code,max r.base r.total,r.total,EVM.Deployment.initial site.val [],[]⟩

def Jobs (readers : List Reader) (sites : List Address) :=
  (readers.zip sites).map (fun (r,site) => r.job site)

theorem receipts {readers : List Reader} {target a b} (sender : Address)
    (checked : ∀ r ∈ readers, Reader.Checked r target a b) (sites : List Address) :
    ∀ job ∈ Jobs readers sites, job.Receipt sender := by
  intro job h
  obtain ⟨⟨r,site⟩,mem,rfl⟩ := List.mem_map.mp h
  apply Bundle.Item.Receipt.priced (checked r (List.of_mem_zip mem).1).client.creation
  exact Nat.le_refl _

variable {readers : List Reader} {sites : List Address} {target sender : Address}
    {j k : State} {d : Relay} {a b : DSL.Contract} {l l' : Layout}
    {rt rt' : Bytes} {fees fees' : Fees}

/-- Check length explicitly because zip alone would silently drop unmatched
    sites or readers. The first client uses the nonce after the proxy. -/
def Placement (sites : List Address) (readers : List Reader) (sender : Address) (nonce : Nat)
    (target admin first second : Address) :=
  sites.length = readers.length ∧ 0 < readers.length ∧
  Bundle.Placed sender (nonce+3) (Jobs readers sites) ∧
  (Bundle.sites (Jobs readers sites)).all (fun x => ![target,admin,first,second].contains x) = true

variable {ds : List Bundle.Item}

private theorem preserveFree {ledger : Bundle.Ledger} {site : Address} {init gas}
    (free : Bundle.Free ledger ds) (apart : site ∉ Bundle.sites ds)
    (ran : Account.launch init ledger sender site gas [] = some j) :
    Bundle.Free j.ledger ds := by
  intro x mem
  have ne : x ≠ site := fun eq => apart (eq ▸ mem)
  unfold launch at ran
  split at ran
  · split at ran <;> cases ran
    simpa only [Account.vacant,publish,ne,↓reduceIte] using free x mem
  · contradiction

theorem Relay.Installed.extend (h : Relay.Installed d a l rt rt' sender target j) (stable : Durable l)
    (commit : Bundle.Deployed sender j.ledger ds k)
    (any : ds ≠ []) (free : target ∉ Bundle.sites ds)
    (first : d.first ∉ Bundle.sites ds) (second : d.second ∉ Bundle.sites ds) :
    Relay.Installed d a l rt rt' sender target k ∧ k.depth = 0 := by
  have curr : (project k target).current = (project j target).current := (commit.outside _ free).2.2
  have same := stable.same curr
  have pc := (commit.outside _ free).1.trans h.proxy
  have active : Typed a l false (project k target) := by
    unfold Typed Good
    rw [same]
    unfold EVM.Storage.State.Valid
    rw [curr]
    exact h.active
  refine ⟨⟨(commit.outside _ first).1.trans h.first,(commit.outside _ second).1.trans h.second,pc,
    same.symm ▸ h.initializes,active,?_⟩,(commit.fresh any).2.2.2.2.2.2⟩
  intro f owner code
  refine ⟨(h.ready f owner code).ordinary,code.symm ▸ pc,?_,owner.symm ▸ active.1⟩
  rw [owner,(commit.fresh any).1]
  exact active.1.1

def Reader.joint (r : Reader) (fees fees' : Fees) (s : Spec) :=
  let req := fun (table : Fees) => Reader.requirement (description r.source).rows.length
    ((table.lookup s.method).getD 0)
  max (req fees) (req fees')

/-- Prefix receipts stay unchanged when appending one funded read whose
    DSL result exists. The call enters at the installed reader, at depth zero. -/
def CanRead (r : Reader) (site : Address) (a : DSL.Contract)
    (fees fees' : Fees) (j : State) (calls : List Invocation) (receipts : List Outcome)
    (last : State) (z : Series.Snap) :=
  last.ledger.code site = r.code ∧
  ∀ (i : Invocation) (s : Spec) (n : Nat),
    let f := i.frame
    f.codeAt = site → f.owner = site → Eligible (description r.source) f s →
    r.joint fees fees' s ≤ f.gas →
    Reader.Predict a s.method {read := z.2, sender := site.val, static := true, args := (ctx s f).args} n →
    ∃ o, series (calls ++ [i]) j = some (receipts ++ [o],o.pending) ∧
      run (i.enter last) f = some o ∧ o.exit = .returned (EVM.write 32 n)

theorem canRead {r : Reader} {site : Address} {calls receipts z}
    (start : series calls j = some (receipts,k))
    (linked : Series.Linked target d a b l l' rt rt' k z)
    (active : Durable l) (future : Durable l')
    (loaded : k.ledger.code site = r.code) (native : Calls.precompile site = false)
    (old : Reader.Available r target d false a a l rt fees)
    (new : Reader.Available r target d true b a l' rt' fees') :
    CanRead r site a fees fees' j calls receipts k z := by
  refine ⟨loaded,?_⟩
  intro i s n f self owner hit paid pred
  have entry : Series.Linked target d a b l l' rt rt' (i.enter k) z := by
    unfold Invocation.enter
    split
    · exact linked
    · exact linked.reset active future _
  have code : (i.enter k).ledger.code f.codeAt = r.code := by
    rw [self]
    unfold Invocation.enter
    split <;> exact loaded
  let table := if z.1 then fees' else fees
  have avail : Reader.Available r target d z.1 (if z.1 then b else a) a
      (if z.1 then l' else l) (if z.1 then rt' else rt) table := by
    unfold table
    cases z.1
    · exact old
    · exact new
  obtain ⟨o,ran,ans⟩ := avail (i.enter k) f s n (self.symm ▸ native) code hit entry.live (by
    unfold table
    split
    · exact Nat.le_trans (Nat.le_max_right _ _) paid
    · exact Nat.le_trans (Nat.le_max_left _ _) paid) (fun _ => by rw [entry.reads,owner]; exact pred)
  rw [Reader.expected,entry.top,ite_eq_left (by decide)] at ans
  exact ⟨o,Series.appendOne start ran,ran,ans⟩

namespace Series

/-- Extending a proxy history with reads. Readers may warm addresses or slots,
    but they cannot modify the ledger or expose a mutable descendant frame. -/
def Endpoint (target : Address) (readers : List Reader) (sites : List Address) (f : Frame) :=
  f.codeAt = f.owner ∧ (f.owner = target ∨ ∃ r, (r,f.owner) ∈ readers.zip sites)

def Mixed (target : Address) (readers : List Reader) (sites : List Address)
    (d : Relay) (a b : DSL.Contract) (l l' : Layout)
    (j : State) (z : Snap) (f : Frame) (o : Outcome) (t : Snap) :=
  if f.owner = target then BoundedStep d a b j z f o t else
    z = t ∧ o.pending.ledger = j.ledger ∧ o.pending.depth = j.depth ∧
      (∀ ev ∈ o.observed, ev.frame.readOnly = true) ∧
      ∃ r, (r,f.owner) ∈ readers.zip sites ∧
        r.Answer target a (if z.1 then b else a) (if z.1 then l' else l) j f o

def Network (target : Address) (d : Relay) (a b : DSL.Contract)
    (l l' : Layout) (rt rt' : Bytes) (code : Address → Bytes) (j : State) (z : Snap) :=
  Linked target d a b l l' rt rt' j z ∧ j.ledger.code = code

theorem Linked.observed {z} (h : Linked target d a b l l' rt rt' j z)
    (stable : Durable l) (stable' : Durable l')
    (same : k.ledger = j.ledger) (depth : k.depth = j.depth) :
    Linked target d a b l l' rt rt' k z := by
  have curr : (project k target).current = (project j target).current := by simp [project,same]
  have keep : Durable (if z.1 then l' else l) := by split <;> assumption
  have reads := keep.same curr
  refine ⟨depth.trans h.top,h.ordinary,same.symm ▸ h.proxy,same.symm ▸ h.first,
    same.symm ▸ h.second,same.symm ▸ h.original,?_,reads.trans h.reads,h.invariant⟩
  unfold Typed Good
  rw [reads]
  unfold EVM.Storage.State.Valid
  rw [curr]
  exact h.typed

theorem mixed {cap nonce ledger}
    (protocol : Relay.Protocol d cap a l rt b l' rt')
    (keep : Retention.KeepsBehavior a b) (before : Runtime a l rt) (after : Runtime b l' rt')
    (stable : Durable l) (stable' : Durable l')
    (retain : ∀ s t, RetainedAcross a l b l' s t → state l' t = state l s)
    (installed : Relay.Installed d a l rt rt' sender target j) (top : j.depth = 0)
    (checked : ∀ r ∈ readers, Reader.Checked r target a b)
    (valid : Bundle.Valid sender nonce (Jobs readers sites))
    (created : Bundle.Deployed sender ledger (Jobs readers sites) j)
    (calls : List Invocation) (ok : ∀ i ∈ calls, Endpoint target readers sites i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      World.Execution.Explains (Network target d a b l l' rt rt' j.ledger.code) (Mixed target readers sites d a b l l')
        calls j (false,state l (project j target)) receipts final last ∧
      Network target d a b l l' rt rt' j.ledger.code final last := by
  have first := installed.ready ⟨target,target,sender,0,[],0,false⟩ rfl rfl
  refine explainSeries (allowed := Endpoint target readers sites)
    (fun h op => ⟨h.1.reset stable stable' op,h.2⟩) ?_
    ⟨⟨top,first.ordinary,installed.proxy,installed.first,installed.second,first.original,
      installed.active,rfl,installed.active.1.2⟩,rfl⟩ ok
  rintro k z f ⟨linked,code⟩ ⟨own,allowed⟩
  by_cases owner : f.owner = target
  · subst target
    obtain ⟨o,t,ran,step,next⟩ := one linked own protocol keep before after retain
    exact ⟨o,t,ran,by simpa only [Mixed,ite_true] using step,next,step.code.trans code⟩
  obtain ⟨r,mem⟩ := allowed.resolve_left owner
  have present : r.job f.owner ∈ Jobs readers sites := List.mem_map.mpr ⟨(r,f.owner),mem,rfl⟩
  have loaded : k.ledger.code f.codeAt = r.code := by rw [own,code]; exact created.installed _ present
  have client := checked r (List.of_mem_zip mem).1
  obtain ⟨old,new⟩ := client.execute linked.ordinary protocol before after
  obtain ⟨o,ran,same,depth,nested,answer⟩ :=
    Reader.restore client linked old new f (own.symm ▸ valid.native present) loaded
  refine ⟨o,z,ran,?_,linked.observed stable stable' same depth,?_⟩
  · rw [Mixed,ite_eq_right owner]
    exact ⟨rfl,same,depth,nested,r,mem,answer⟩
  · rw [same,code]

end Series

end Hence.IR.Auto.Migration

namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration

def ProxyClients (sites : List Address) (costs : List (String × Nat × Nat)) (readers : List Reader) (fees fees' : Fees)
    (schedule : List (List (String × Nat × Nat))) (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ProxyRights costs readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior raw init rt raw' init' rt' ∧
  Placement sites readers sender nonce target admin firstAddr secondAddr

/-- The only ledger assumptions are vacancy at all proposed deployment sites.
    Each reader uses its own ABI and the larger of its two frame budgets. -/
theorem ProxyClients.histories {sites sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p raw init rt raw' init' rt' readers fees fees' schedule costs}
    (cert : ProxyClients sites costs readers fees fees' schedule sender nonce target deploy code admin firstAddr secondAddr
        cap l l' p true true raw init rt raw' init' rt') :
    ∃ (d : Relay) (a b : DSL.Contract) (xs ys : Genesis),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      EVM.Create.Sequence sender nonce d.first d.second target ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      Relay.Protocol d cap a l rt b l' rt' ∧
      costs = proxyQuotes a fees fees' ∧
      Rights target d false a a l rt fees ∧ Rights target d true a b l' rt' fees' ∧
      Bundle.Valid sender (nonce+3) (Jobs readers sites) ∧
      schedule = readers.map (Reader.quoteReader fees fees') ∧
      ∀ {ledger}, Bundle.Free ledger (Jobs readers sites) → Account.vacant ledger d.first → Account.vacant ledger d.second →
        Account.vacant ledger target →
        ∃ s t j start, Account.launch init ledger sender d.first (Genesis.cap xs (slot l) init rt) [] = some s ∧
          Account.launch init' s.ledger sender d.second (Genesis.cap ys (slot l') init' rt') [] = some t ∧
          Account.launch deploy t.ledger sender target (Genesis.cap xs (slot l) deploy code) [] = some j ∧
          Relay.Installed d a l rt rt' sender target j ∧
          Bundle.Deployed sender j.ledger (Jobs readers sites) start ∧
          Relay.Installed d a l rt rt' sender target start ∧
          ∀ calls : List Invocation, (∀ i ∈ calls, Series.Endpoint target readers sites i.frame) →
            ∃ receipts final last, series calls start = some (receipts,final) ∧
              World.Execution.Explains (Series.Network target d a b l l' rt rt' start.ledger.code)
                (Series.Mixed target readers sites d a b l l')
                calls start (false,state l (project start target)) receipts final last ∧
              Series.Linked target d a b l l' rt rt' final last ∧
              Series.Next target a b l l' fees fees' start calls receipts final last ∧
              final.ledger.code = start.ledger.code ∧
              ∀ (r : Reader) site, (r,site) ∈ readers.zip sites →
                CanRead r site a fees fees' start calls receipts final last := by
  obtain ⟨cert,placed⟩ := cert
  obtain ⟨d,a,b,xs,ys,img,cfg,seq,v,v',boot,protocol,quotes,old,new,stable,stable',keep,iso,retain,deploys⟩ := cert.system
  have checked : ∀ r ∈ readers, Reader.Checked r target a b := by
    obtain ⟨_,x,y,_,_,w,w',_,clients⟩ := cert.1.1.2
    have same : x = a := congrArg DSL.Source.Program.contract
      (Option.some.inj (w.program.symm.trans (Version.program (.fixed v))))
    have same' : y = b := congrArg DSL.Source.Program.contract
      (Option.some.inj (w'.program.symm.trans (Version.program (.fixed v'))))
    subst x y
    exact fun r hr => (clients r hr).1
  have valid : Bundle.Valid sender (nonce+3) (Jobs readers sites) :=
    ⟨placed.2.2.1,receipts sender checked sites⟩
  have sep : ∀ x ∈ Bundle.sites (Jobs readers sites), x ∉ [target,d.admin,d.first,d.second] := by
    rw [cfg]
    simpa using placed.2.2.2
  have any : Jobs readers sites ≠ [] := by
    intro empty
    have zero : (Jobs readers sites).length = 0 := by rw [empty]; rfl
    simp [Jobs,placed.1] at zero
    have pos := placed.2.1
    simp [zero] at pos
  have dis1 : d.first ∉ Bundle.sites (Jobs readers sites) := fun mem => sep _ mem (by simp)
  have dis2 : d.second ∉ Bundle.sites (Jobs readers sites) := fun mem => sep _ mem (by simp)
  have dis3 : target ∉ Bundle.sites (Jobs readers sites) := fun mem => sep _ mem (by simp)
  refine ⟨d,a,b,xs,ys,img,cfg,seq,v,v',boot,protocol,quotes,old,new,valid,cert.1.2.1,?_⟩
  intro ledger vacant first second proxy
  obtain ⟨s,t,j,r,r',rProxy,start⟩ := deploys first second proxy
  have free := preserveFree (preserveFree (preserveFree vacant dis1 r) dis2 r') dis3 rProxy
  have created := valid.deploy free
  obtain ⟨installed,top⟩ := Relay.Installed.extend start stable created any dis3 dis1 dis2
  refine ⟨s,t,j,_,r,r',rProxy,start,created,installed,?_⟩
  intro calls ok
  obtain ⟨out,final,last,runSeries,steps,linked,preserved⟩ :=
    Series.mixed protocol keep v.runtime v'.runtime stable stable' retain installed top checked valid created calls ok
  have next := Series.usable runSeries linked old new stable stable' protocol keep
    v.runtime v'.runtime iso retain
  refine ⟨out,final,last,runSeries,steps,linked,next,preserved,?_⟩
  intro client site mem
  have present : client.job site ∈ Jobs readers sites := List.mem_map.mpr ⟨(client,site),mem,rfl⟩
  have loaded : final.ledger.code site = client.code := by
    rw [preserved]
    exact created.installed _ present
  obtain ⟨visible,later⟩ := cert.1.2.2 d a b (.fixed v) (.fixed v') protocol client (List.of_mem_zip mem).1
  exact Migration.canRead runSeries linked stable stable' loaded (valid.native present) visible later

end Hence.IR.Auto
