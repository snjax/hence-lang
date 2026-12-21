import Hence.IR.Auto.MigrationCalls
import Hence.IR.Auto.CreationGas
import Hence.Proof.Account.Proxy.Certified

/-! Bind the proxy constructor to the original implementation's checked
    genesis plan. All three launches run the actual creation bytes. -/
namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account
namespace Migration

def Boot (xs : Genesis) (l : Layout) (init rt : Bytes) :=
  ∀ sender addr value gas access,
    EVM.Deployment.run init sender addr value gas access =
      Genesis.receipt xs (slot l) init rt sender addr value gas access

def Budget (xs : Genesis) (l : Layout) (init rt : Bytes) (x : Proxy.Setup) :=
  Genesis.cap xs (slot l) init rt + EVM.Deployment.accessFee x.access ≤ x.gas

def genesisState (xs : Genesis) (l : Layout) (x : Proxy.Setup) (target : Address) :=
  Genesis.apply (slot l) xs x.sender.val (EVM.Deployment.initial target.val x.access)

variable {xs : Genesis} {l : Layout} {init rt : Bytes}
  {target : Address} {x : Proxy.Setup}

theorem Boot.installs (h : Boot xs l init rt) (enough : Budget xs l init rt x) :
    ∃ paid, EVM.Deployment.run init x.sender.val target.val 0 x.gas x.access =
      .created rt (genesisState xs l x target) paid := by
  have bound := Genesis.upper xs (slot l) init rt x.sender.val (EVM.Deployment.initial target.val x.access)
  unfold Budget at enough
  rw [h,Genesis.receipt,ite_eq_left rfl,EVM.Deployment.install,
    ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨_,rfl⟩

theorem Boot.launch {ledger : Calls.Ledger Accounts} (h : Boot xs l init rt)
    (free : Account.vacant ledger target) (enough : Budget xs l init rt x) :
    Account.launch init ledger x.sender target x.gas x.access =
      some (publish ledger target rt (genesisState xs l x target)) := by
  obtain ⟨_,installed⟩ := h.installs (target := target) enough
  rw [Account.launch,ite_eq_left free,installed]

structure Installed (d : Proxy.Recode.Image) (a : DSL.Contract) (l : Layout) (rt rt' : Bytes)
    (sender target : Address) (j : State) : Prop where
  first : j.ledger.code d.first = rt
  second : j.ledger.code d.second = rt'
  proxy : j.ledger.code target = d.runtime
  initializes : a.initializes sender.val [] {result := .success 0} (state l (project j target))
  active : Typed a l false (project j target)
  ready : ∀ f : Frame, f.owner = target → f.codeAt = target → WorldReady a l d.runtime j f

end Migration
open Migration

/-- All three constructors are closed. A separate witness for the earlier
    checked plan ties even creator-dependent assignments to the proxy. -/
def ProxyDeployment (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ProxyMigration code admin firstAddr secondAddr cap l l' p abi behavior false false
    raw init rt raw' init' rt' ∧
  ∃ a xs, Verified raw a l xs init rt ∧ Boot xs l deploy code

theorem ProxyDeployment.launch {deploy code admin firstAddr secondAddr cap l l' p abi behavior
    raw init rt raw' init' rt'}
    (cert : ProxyDeployment deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt') :
    ∃ (d : Proxy.Recode.Image) (a b : DSL.Contract) (xs ys : Genesis),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      Protocol d cap a l rt b l' rt' ∧
      ∀ {target ledger}, Proxy.Placement d.toConfig target ledger → ∀ x y z,
        Budget xs l init rt x → Budget ys l' init' rt' y → Budget xs l deploy code z →
        ∃ s t j, Account.launch init ledger x.sender d.first x.gas x.access = some s ∧
          Account.launch init' s.ledger y.sender d.second y.gas y.access = some t ∧
          Account.launch deploy t.ledger z.sender target z.gas z.access = some j ∧
          Installed d a l rt rt' z.sender target j := by
  obtain ⟨proxy,a,xs,old,boot⟩ := cert
  obtain ⟨d,left,b,img,cfg,v,v',protocol⟩ := proxy.protocol
  have decode := v.program.symm.trans (Version.program (.fixed old))
  have eq : left = a := congrArg DSL.Source.Program.contract (Option.some.inj decode)
  subst left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,storage,_⟩ := proxy
  cases v' with
  | @fixed ys next =>
    refine ⟨d,a,b,xs,ys,img,cfg,old,next,boot,protocol,?_⟩
    intro target ledger atAddr x y z enough1 enough2 enough
    let s := publish ledger d.first rt (genesisState xs l x d.first)
    let t := publish s.ledger d.second rt' (genesisState ys l' y d.second)
    let j := publish t.ledger target code (genesisState xs l z target)
    have free2 : Account.vacant s.ledger d.second := by
      simp [Account.vacant,s,publish,Ne.symm atAddr.distinct,atAddr.free2.1,atAddr.free2.2]
    have free : Account.vacant t.ledger target := by
      simp [Account.vacant,t,s,publish,Ne.symm atAddr.first,Ne.symm atAddr.second,
        atAddr.free.1,atAddr.free.2]
    have proxyCode : j.ledger.code target = d.runtime := by simp [j,publish,img]
    have current : (genesisState xs l z target).current = (project j target).current := by
      simp [project,j,publish]
    -- Replay the verified first constructor at the proxy creator. Only
    -- the returned code and the sufficient budget change.
    let z' := {z with gas := Genesis.cap xs (slot l) init rt + EVM.Deployment.accessFee z.access}
    have original : Boot xs l init rt := old.creation
    obtain ⟨_,ran⟩ := original.installs (target := target) (x := z') (Nat.le_refl _)
    have ready := (old.fresh z'.sender.isLt ran).2.reset storage.stable current
    refine ⟨s,t,j,original.launch atAddr.free1 enough1,Boot.launch next.creation free2 enough2,
      boot.launch free enough,?_,?_,proxyCode,?_,(protocol.start _).mpr ready,?_⟩
    · simp [j,t,s,publish,atAddr.first,atAddr.distinct]
    · simp [j,t,publish,atAddr.second]
    · rw [← storage.stable.same current]
      exact (old.initializes _ _ _ z.sender.isLt).1
    · intro f owner dest
      refine ⟨dest ▸ atAddr.native,dest ▸ proxyCode,?_,owner ▸ ready.1⟩
      rw [owner]
      exact ready.1.1

end Hence.IR.Auto
