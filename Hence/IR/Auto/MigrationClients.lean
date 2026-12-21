import Hence.IR.Auto.MigrationRights
import Hence.Proof.Bundle.Launch

/-! Install every supplied reader after the two implementations and their proxy.
    Deployment uses the actual checked constructor for each site. A finite prefix
    of direct proxy invocations preserves all reader runtimes. -/
namespace Hence.IR.Auto.Migration
open World World.Execution Proof Proof.Account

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
    {j k : State} {d : Proxy.Recode.Image} {a b : DSL.Contract} {l l' : Layout}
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

theorem Installed.extend (h : Installed d a l rt rt' sender target j) (stable : Durable l)
    (commit : Bundle.Deployed sender j.ledger ds k)
    (any : ds ≠ []) (free : target ∉ Bundle.sites ds)
    (first : d.first ∉ Bundle.sites ds) (second : d.second ∉ Bundle.sites ds) :
    Installed d a l rt rt' sender target k ∧ k.depth = 0 := by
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

open DSL.ViewRouter DSL.StaticForward Proof.ViewRouter
open Proof.StaticForward (ctx)
set_option maxRecDepth 5000
attribute [local irreducible] run eval drive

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
    ∃ (d : Proxy.Recode.Image) (a b : DSL.Contract) (xs ys : Genesis),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      EVM.Create.Sequence sender nonce d.first d.second target ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      Protocol d cap a l rt b l' rt' ∧
      costs = proxyQuotes a fees fees' ∧
      Rights target d false a a l rt fees ∧ Rights target d true a b l' rt' fees' ∧
      Bundle.Valid sender (nonce+3) (Jobs readers sites) ∧
      schedule = readers.map (Reader.quoteReader fees fees') ∧
      ∀ {ledger}, Bundle.Free ledger (Jobs readers sites) → Account.vacant ledger d.first → Account.vacant ledger d.second →
        Account.vacant ledger target →
        ∃ s t j start, Account.launch init ledger sender d.first (Genesis.cap xs (slot l) init rt) [] = some s ∧
          Account.launch init' s.ledger sender d.second (Genesis.cap ys (slot l') init' rt') [] = some t ∧
          Account.launch deploy t.ledger sender target (Genesis.cap xs (slot l) deploy code) [] = some j ∧
          Installed d a l rt rt' sender target j ∧
          Bundle.Deployed sender j.ledger (Jobs readers sites) start ∧
          Installed d a l rt rt' sender target start ∧
          ∀ calls : List Invocation, (∀ i ∈ calls, i.frame.owner = target ∧ i.frame.codeAt = target) →
            ∃ receipts final last, series calls start = some (receipts,final) ∧
              World.Execution.Explains (Series.Linked target d a b l l' rt rt') (Series.Step d a b)
                calls start (false,state l (project start target)) receipts final last ∧
              Series.Linked target d a b l l' rt rt' final last ∧
              Series.Next target a b l l' fees fees' start calls receipts final last ∧
              final.ledger.code = start.ledger.code ∧
              ∀ (r : Reader) site, (r,site) ∈ readers.zip sites →
                CanRead r site a fees fees' start calls receipts final last := by
  obtain ⟨cert,placed⟩ := cert
  obtain ⟨d,a,b,xs,ys,img,cfg,seq,v,v',boot,protocol,quotes,old,new,stable,stable',runs,deploys⟩ := cert.system
  obtain ⟨_,_,_,_,_,_,_,_,clients⟩ := cert.1.1.2
  have valid : Bundle.Valid sender (nonce+3) (Jobs readers sites) :=
    ⟨placed.2.2.1,receipts sender (fun r hr => (clients r hr).1) sites⟩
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
  obtain ⟨installed,top⟩ := start.extend stable created any dis3 dis1 dis2
  refine ⟨s,t,j,_,r,r',rProxy,start,created,installed,?_⟩
  intro calls ok
  obtain ⟨out,final,last,runSeries,steps,linked,next⟩ := runs _ installed top calls ok
  have preserved := Series.keepsCode steps
  refine ⟨out,final,last,runSeries,steps,linked,next,preserved,?_⟩
  intro client site mem
  have present : client.job site ∈ Jobs readers sites := List.mem_map.mpr ⟨(client,site),mem,rfl⟩
  have loaded : final.ledger.code site = client.code := by
    rw [preserved]
    exact created.installed _ present
  obtain ⟨visible,later⟩ := cert.1.2.2 d a b (.fixed v) (.fixed v') protocol client (List.of_mem_zip mem).1
  exact Migration.canRead runSeries linked stable stable' loaded (valid.native present) visible later

end Hence.IR.Auto
