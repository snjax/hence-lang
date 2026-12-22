import Hence.IR.Auto.BoundedMigration
import Hence.IR.Auto.MigrationDeploy

/-! Closed constructors for the bounded relay. The checked width table and
    the administrator path both refer to the bytes created at the proxy. -/
namespace Hence.IR.Auto
open World World.Execution Proof Proof.Account Migration

def BoundedDeployment (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  BoundedMigration code admin firstAddr secondAddr cap l l' p abi behavior false false
    raw init rt raw' init' rt' ∧
  ∃ a xs, Verified raw a l xs init rt ∧ Boot xs l deploy code

theorem BoundedDeployment.launch {deploy code admin firstAddr secondAddr cap l l' p abi behavior
    raw init rt raw' init' rt'}
    (cert : BoundedDeployment deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt') :
    let d : Proxy.Config := ⟨admin,firstAddr,secondAddr,true⟩
    ∃ (w : ProxyWidths.Table) (a b : DSL.Contract) (xs ys : Genesis),
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      BoundedMigration.Protocol d w code cap a l rt b l' rt' ∧
      ∀ {target ledger}, Proxy.Placement d target ledger → ∀ x y z,
        Budget xs l init rt x → Budget ys l' init' rt' y → Budget xs l deploy code z →
        ∃ s t j, Account.launch init ledger x.sender d.first x.gas x.access = some s ∧
          Account.launch init' s.ledger y.sender d.second y.gas y.access = some t ∧
          Account.launch deploy t.ledger z.sender target z.gas z.access = some j ∧
          InstalledAt d code a l rt rt' z.sender target j := by
  obtain ⟨proxy,a,xs,old,boot⟩ := cert
  obtain ⟨w,left,b,v,v',protocol⟩ := proxy.protocol
  have decode := v.program.symm.trans (Version.program (.fixed old))
  have eq : left = a := congrArg DSL.Source.Program.contract (Option.some.inj decode)
  subst left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,storage,_⟩ := proxy
  cases v' with
  | @fixed ys next =>
    refine ⟨w,a,b,xs,ys,old,next,boot,protocol,?_⟩
    intro target ledger atAddr
    exact boot.launch old next storage.stable protocol.start atAddr

/-- Consecutive zero-value CREATEs with a shared sender, empty access lists
    and the respective verified genesis budgets. -/
def BoundedSequence (sender : Address) (nonce : Nat) (target : Address)
    (deploy code : Bytes) (admin firstAddr secondAddr : Address) (cap : Nat)
    (l l' : Layout) (p : Plan) (abi behavior : Bool)
    (raw : List Nat) (init rt : Bytes) (raw' : List Nat) (init' rt' : Bytes) : Prop :=
  BoundedDeployment deploy code admin firstAddr secondAddr cap l l' p abi behavior
    raw init rt raw' init' rt' ∧
  EVM.Create.Sequence sender nonce firstAddr secondAddr target ∧
    10 < sender.val ∧ admin ≠ target

theorem BoundedSequence.launch {sender nonce target deploy code admin firstAddr secondAddr cap
    l l' p abi behavior raw init rt raw' init' rt'}
    (cert : BoundedSequence sender nonce target deploy code admin firstAddr secondAddr cap l l' p abi behavior
      raw init rt raw' init' rt') :
    let d : Proxy.Config := ⟨admin,firstAddr,secondAddr,true⟩
    ∃ (w : ProxyWidths.Table) (a b : DSL.Contract) (xs ys : Genesis),
      EVM.Create.Sequence sender nonce d.first d.second target ∧
      Verified raw a l xs init rt ∧ Verified raw' b l' ys init' rt' ∧ Boot xs l deploy code ∧
      BoundedMigration.Protocol d w code cap a l rt b l' rt' ∧
      ∀ {ledger}, Account.vacant ledger d.first → Account.vacant ledger d.second →
        Account.vacant ledger target →
        ∃ s t j, Account.launch init ledger sender d.first (Genesis.cap xs (slot l) init rt) [] = some s ∧
          Account.launch init' s.ledger sender d.second (Genesis.cap ys (slot l') init' rt') [] = some t ∧
          Account.launch deploy t.ledger sender target (Genesis.cap xs (slot l) deploy code) [] = some j ∧
          InstalledAt d code a l rt rt' sender target j := by
  obtain ⟨w,a,b,xs,ys,v,v',boot,protocol,deploys⟩ := cert.1.launch
  refine ⟨w,a,b,xs,ys,cert.2.1,v,v',boot,protocol,?_⟩
  intro ledger first second free
  exact deploys (placed cert.2.1 first second free)
    ⟨sender,_,[]⟩ ⟨sender,_,[]⟩ ⟨sender,_,[]⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
end Hence.IR.Auto
