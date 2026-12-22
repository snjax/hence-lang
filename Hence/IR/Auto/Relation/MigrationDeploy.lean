import Hence.IR.Auto.MigrationDeploy
import Hence.IR.Auto.Relation.MigrationCalls

namespace Hence.IR.Auto.Relation
open World World.Execution Proof Proof.Account Migration

abbrev Route := Option (Address × Nat × Address)

def Consecutive (d : Proxy.Config) (route : Route) :=
  match route with
  | none => True
  | some (sender, nonce, target) =>
    EVM.Create.Sequence sender nonce d.first d.second target ∧ 10 < sender.val ∧ d.admin ≠ target

def Launch (d : Proxy.Config) (route : Route)
    (P : Address → Calls.Ledger Accounts → Proxy.Setup → Proxy.Setup → Proxy.Setup → Prop) :=
  Consecutive d route ∧ match route with
  | none => ∀ {target ledger}, Proxy.Placement d target ledger → ∀ x y z, P target ledger x y z
  | some (sender,_,target) => ∀ {ledger}, Account.vacant ledger d.first → Account.vacant ledger d.second →
      Account.vacant ledger target → ∀ gx ax gy ay gz az,
      P target ledger ⟨sender,gx,ax⟩ ⟨sender,gy,ay⟩ ⟨sender,gz,az⟩

theorem Consecutive.launch {d route P} (seq : Consecutive d route)
    (go : ∀ {target ledger}, Proxy.Placement d target ledger → ∀ x y z, P target ledger x y z) :
    Launch d route P := by
  refine ⟨seq,?_⟩
  match route with
  | none => exact @go
  | some _ => exact fun {_} h k m _ _ _ _ _ _ => go (Migration.placed seq.1 h k m) _ _ _

/-- Three literal creation images establish the exact storage, code and
    epoch consumed by the ordinary forwarding and upgrade certificates. -/
def Begins (raw : List Nat) (l r : Layout) (name : String) (cap : Nat)
    (init rt init' rt' deploy code : EVM.Bytes) (admin first second : Address) (route : Route) :=
  ∃ a, Version.decoded false raw = some ⟨a,[]⟩ ∧ Boot ⟨[],[],[]⟩ l deploy code ∧
    Launch ⟨admin,first,second,true⟩ route fun target ledger x y z =>
      Budget ⟨[],[],[]⟩ l init rt x → Budget ⟨[],[],[]⟩ r init' rt' y →
      Budget ⟨[],[],[]⟩ l deploy code z →
      ∃ s t j, Account.launch init ledger x.sender first x.gas x.access = some s ∧
        Account.launch init' s.ledger y.sender second y.gas y.access = some t ∧
        Account.launch deploy t.ledger z.sender target z.gas z.access = some j ∧
        j.ledger.code first = rt ∧ j.ledger.code second = rt' ∧ j.ledger.code target = code ∧
        a.initializes z.sender.val [] {result := .success 0} (decode l name (project j target)) ∧
        Epoch a l name cap false (project j target) ∧
        ∀ f : World.Frame, f.owner = target → f.codeAt = target → WorldReady a l code j f

theorem Verified.begins {raw a l name cap init rt next b r limit init' rt' deploy code
    admin first second route}
    (old : Verified raw a l name cap ⟨[],[],[]⟩ init rt)
    (later : Verified next b r name limit ⟨[],[],[]⟩ init' rt')
    (stable : Durable l)
    (boot : Boot ⟨[],[],[]⟩ l deploy code)
    (seq : Consecutive ⟨admin,first,second,true⟩ route) :
    Begins raw l r name cap init rt init' rt' deploy code admin first second route := by
  refine ⟨a,old.source.decoded,boot,seq.launch ?_⟩
  intro target ledger place x y z enough1 enough2 enough
  obtain ⟨s,t,j,f1,f2,f3,firstCode,secondCode,image,current,original⟩ :=
    triple place (Boot.installs old.creation enough1) (Boot.installs later.creation enough2)
      (boot.installs enough)
  obtain ⟨accepted,sound⟩ := old.initializes z.sender.val target.val z.access z.sender.isLt
  obtain ⟨decodeEq,ready⟩ := sound.same current (stable.same current)
  refine ⟨s,t,j,f1,f2,f3,firstCode,secondCode,image,decodeEq.symm ▸ accepted,⟨ready,?_⟩,?_⟩
  · exact congrFun current _
  · intro f owner dest
    refine ⟨dest ▸ place.native,dest ▸ image,?_,owner ▸ ready.ordinary⟩
    rw [owner,original]
    exact sound.ordinary.1
end Hence.IR.Auto.Relation
