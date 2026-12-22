import Hence.EVM.CreateAddress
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

/-- The three constructors may have different cost models and argument lists.
    Only their exact created images and storage results are used here. -/
def Creates (init rt : Bytes) (x : Proxy.Setup) (target : Address) (s : EVM.Storage.State) :=
  ∃ paid, EVM.Deployment.run init x.sender.val target.val 0 x.gas x.access = .created rt s paid

theorem Creates.launch {ledger : Calls.Ledger Accounts} {s : EVM.Storage.State}
    (h : Creates init rt x target s) (free : Account.vacant ledger target) :
    Account.launch init ledger x.sender target x.gas x.access = some (publish ledger target rt s) := by
  obtain ⟨_,installed⟩ := h
  rw [Account.launch,ite_eq_left free,installed]

theorem triple {d : Proxy.Config} {ledger : Calls.Ledger Accounts} {init' rt' deploy code : Bytes}
    {u v w : EVM.Storage.State} {y z : Proxy.Setup} (atAddr : Proxy.Placement d target ledger)
    (a : Creates init rt x d.first u) (b : Creates init' rt' y d.second v)
    (c : Creates deploy code z target w) :
    ∃ s t j, Account.launch init ledger x.sender d.first x.gas x.access = some s ∧
      Account.launch init' s.ledger y.sender d.second y.gas y.access = some t ∧
      Account.launch deploy t.ledger z.sender target z.gas z.access = some j ∧
      j.ledger.code d.first = rt ∧ j.ledger.code d.second = rt' ∧ j.ledger.code target = code ∧
      (project j target).current = w.current ∧ j.ledger.state.original target = w.current := by
  let s := publish ledger d.first rt u
  let t := publish s.ledger d.second rt' v
  let j := publish t.ledger target code w
  have free2 : Account.vacant s.ledger d.second := by
    simp [Account.vacant,s,publish,Ne.symm atAddr.distinct,atAddr.free2.1,atAddr.free2.2]
  have free : Account.vacant t.ledger target := by
    simp [Account.vacant,t,s,publish,Ne.symm atAddr.first,Ne.symm atAddr.second,
      atAddr.free.1,atAddr.free.2]
  refine ⟨s,t,j,a.launch atAddr.free1,b.launch free2,c.launch free,?_⟩
  simp [j,t,s,project,publish,atAddr.first,atAddr.second,atAddr.distinct]

theorem placed {d : Proxy.Config} {sender nonce ledger}
    (seq : EVM.Create.Sequence sender nonce d.first d.second target)
    (first : Account.vacant ledger d.first) (second : Account.vacant ledger d.second)
    (free : Account.vacant ledger target) : Proxy.Placement d target ledger := by
  obtain ⟨_,_,_,_,diff,n1,n2,_,_,_,h1,h2,h3⟩ := seq
  have away {a : Address} (h : 10 < a.val) : Calls.precompile a = false := by
    simp [Calls.precompile,Nat.not_le_of_lt h]
  exact ⟨diff,n1,n2,free,first,second,away h3,away h1,away h2⟩

/-- The deployment proof only needs the relay's addresses and exact bytes. -/
structure InstalledAt (d : Proxy.Config) (code : Bytes) (a : DSL.Contract) (l : Layout) (rt rt' : Bytes)
    (sender target : Address) (j : State) : Prop where
  first : j.ledger.code d.first = rt
  second : j.ledger.code d.second = rt'
  proxy : j.ledger.code target = code
  initializes : a.initializes sender.val [] {result := .success 0} (state l (project j target))
  active : Typed a l false (project j target)
  ready : ∀ f : Frame, f.owner = target → f.codeAt = target → WorldReady a l code j f

theorem Boot.launch {d : Proxy.Config} {raw raw' a b l' ys init' rt' deploy code}
    (boot : Boot xs l deploy code)
    (old : Verified raw a l xs init rt) (next : Verified raw' b l' ys init' rt')
    (stable : Durable l) (start : ∀ s, Typed a l false s ↔ Ready a l s)
    {ledger} (atAddr : Proxy.Placement d target ledger) (x y z : Proxy.Setup)
    (enough1 : Budget xs l init rt x) (enough2 : Budget ys l' init' rt' y)
    (enough : Budget xs l deploy code z) :
    ∃ s t j, Account.launch init ledger x.sender d.first x.gas x.access = some s ∧
      Account.launch init' s.ledger y.sender d.second y.gas y.access = some t ∧
      Account.launch deploy t.ledger z.sender target z.gas z.access = some j ∧
      InstalledAt d code a l rt rt' z.sender target j := by
  obtain ⟨s,t,j,f1,f2,f3,firstCode,secondCode,proxyCode,copied,originalState⟩ :=
    triple atAddr (Boot.installs old.creation enough1) (Boot.installs next.creation enough2)
      (boot.installs enough)
  have current := copied.symm
  -- Replay the verified first constructor at the proxy creator. Only
  -- the returned code and the sufficient budget change.
  let z' := {z with gas := Genesis.cap xs (slot l) init rt + EVM.Deployment.accessFee z.access}
  have original : Boot xs l init rt := old.creation
  obtain ⟨_,ran⟩ := original.installs (target := target) (x := z') (Nat.le_refl _)
  have ready := (old.fresh z'.sender.isLt ran).2.reset stable current
  refine ⟨s,t,j,f1,f2,f3,firstCode,secondCode,proxyCode,?_,(start _).mpr ready,?_⟩
  · rw [← stable.same current]
    exact (old.initializes _ _ _ z.sender.isLt).1
  · intro f owner dest
    refine ⟨dest ▸ atAddr.native,dest ▸ proxyCode,?_,owner ▸ ready.1⟩
    rw [owner,originalState,current]
    exact ready.1.1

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
    obtain ⟨s,t,j,f1,f2,f3,post⟩ :=
      boot.launch old next storage.stable protocol.start atAddr x y z enough1 enough2 enough
    subst code
    exact ⟨s,t,j,f1,f2,f3,post.first,post.second,post.proxy,post.initializes,post.active,post.ready⟩

/-- Three consecutive CREATE addresses, including the eventual proxy.
    Submit these zero-value transactions from the same sender and nonce
    sequence. Signatures and ETH settlement belong to the envelope. -/
def ProxySequence (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  ProxyDeployment deploy code admin firstAddr secondAddr cap l l' p abi behavior
    raw init rt raw' init' rt' ∧
  EVM.Create.Sequence sender nonce firstAddr secondAddr target ∧
    10 < sender.val ∧ admin ≠ target

theorem ProxySequence.launch {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior raw init rt raw' init' rt'}
    (cert : ProxySequence sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt') :
    ∃ (d : Proxy.Recode.Image) (a b : DSL.Contract) (xs ys : Genesis),
      d.runtime = code ∧ d.toConfig = ⟨admin,firstAddr,secondAddr,true⟩ ∧
      EVM.Create.Sequence sender nonce d.first d.second target ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      Protocol d cap a l rt b l' rt' ∧
      ∀ {ledger}, Account.vacant ledger d.first → Account.vacant ledger d.second →
        Account.vacant ledger target →
        ∃ s t j, Account.launch init ledger sender d.first (Genesis.cap xs (slot l) init rt) [] = some s ∧
          Account.launch init' s.ledger sender d.second (Genesis.cap ys (slot l') init' rt') [] = some t ∧
          Account.launch deploy t.ledger sender target (Genesis.cap xs (slot l) deploy code) [] = some j ∧
          Installed d a l rt rt' sender target j := by
  obtain ⟨d,a,b,xs,ys,img,cfg,v,v',boot,protocol,deploys⟩ := cert.1.launch
  have seq : EVM.Create.Sequence sender nonce d.first d.second target := by rw [cfg]; exact cert.2.1
  refine ⟨d,a,b,xs,ys,img,cfg,seq,v,v',boot,protocol,?_⟩
  intro ledger first second free
  exact deploys (placed seq first second free)
    ⟨sender,_,[]⟩ ⟨sender,_,[]⟩ ⟨sender,_,[]⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
end Hence.IR.Auto
