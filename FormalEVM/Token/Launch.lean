import FormalEVM.Token.ProxyState
import FormalEVM.EVM.CreateAddress

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account Proof.Account.Proxy EVM.Deployment
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

def startBook (a : Version) (sender : Address) : Snapshot :=
  ⟨false,genesis a sender.val⟩

/-- Each CREATE is a fresh transaction. Its gas receipt and log belong to
    the constructor. The published ledger starts with a fresh transaction
    journal while retaining the deployed code and all persistent words. -/
structure Flights (d : Config) (target : Address) (a b : Version) (init init' proxy : Bytes)
    (paid paid' : Nat) (l : Calls.Ledger Accounts) (x y p : Setup) (j : State) : Prop where
  launches : ∃ first second,
    launch init l x.sender d.first x.gas x.access = some first ∧
    launch init' first.ledger y.sender d.second y.gas y.access = some second ∧
    launch proxy second.ledger p.sender target p.gas p.access = some j
  first : EVM.Deployment.run init x.sender.val d.first.val 0 x.gas x.access =
    .created a.runtime (initial d.first.val x.access) (paid + accessFee x.access)
  second : EVM.Deployment.run init' y.sender.val d.second.val 0 y.gas y.access =
    .created b.runtime (initial d.second.val y.access) (paid' + accessFee y.access)
  issued : EVM.Deployment.run proxy p.sender.val target.val 0 p.gas p.access =
    .created d.runtime (minted a p.sender.val target.val p.access)
      (price proxy d.runtime p.sender.val target.val p.access)
  model : a.spec.initializes p.sender.val [] ⟨.success 0, issuance a p.sender.val⟩
    (genesis a p.sender.val)
  event : Trace (Creation.env p.sender.val target.val) (initial target.val p.access)
    (issuance a p.sender.val) (minted a p.sender.val target.val p.access).logs
  slots : ∀ k, j.ledger.state.current target k =
    if k = balanceSlot p.sender.val then a.params.supply else 0
  bare : ∀ k, j.ledger.state.current d.first k = 0 ∧ j.ledger.state.current d.second k = 0
  frame : ∀ addr, addr ≠ d.first → addr ≠ d.second → addr ≠ target →
    j.ledger.state.current addr = l.state.current addr ∧
    j.ledger.code addr = l.code addr ∧ j.ledger.nonce addr = l.nonce addr
  fresh : j.ledger.state.original = j.ledger.state.current ∧ j.ledger.state.logs = []

variable {d : Config} {target sender : Address} {a b : Version} {keys : Scope}
    {init init' proxy : Bytes} {paid paid' nonce : Nat} {l : Calls.Ledger Accounts}

private theorem implementation (h : Bare a init paid) (to : Address)
    {x : Setup} (enough : x.enough (base init) paid) :
    EVM.Deployment.run init x.sender.val to.val 0 x.gas x.access =
    .created a.runtime (initial to.val x.access) (paid + accessFee x.access) := by
  unfold Setup.enough at enough
  rw [h.1.receipt,ite_eq_left rfl,install,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem launchAll (old : Bare a init paid) (fresh : Bare b init' paid')
    (boot : Boot a proxy d.runtime) (wide : d.wide = true)
    (sites : Placement d target l) {x y p : Setup}
    (one : x.enough (base init) paid) (two : y.enough (base init') paid')
    (three : price proxy d.runtime p.sender.val target.val p.access ≤ p.gas)
    (good : p.sender.val ≠ 0) (apart : Apart keys (.balance p.sender.val))
    (reserved : ∀ c, keys c → tag ≠ c.slot) (safe : tag ≠ balanceSlot p.sender.val) :
    ∃ j, Flights d target a b init init' proxy paid paid' l x y p j ∧
      Ready d target a b keys j (startBook a p.sender) := by
  obtain ⟨deployed,stored,event⟩ := boot.ready good p.sender.isLt three apart reserved safe
  let first := publish l d.first a.runtime (initial d.first.val x.access)
  let second := publish first.ledger d.second b.runtime (initial d.second.val y.access)
  let post := minted a p.sender.val target.val p.access
  let j := publish second.ledger target d.runtime post
  have free2 : vacant first.ledger d.second := by
    simp [vacant,first,publish,Ne.symm sites.distinct,sites.free2.1,sites.free2.2]
  have free3 : vacant second.ledger target := by
    simp [vacant,second,first,publish,Ne.symm sites.first,Ne.symm sites.second,
      sites.free.1,sites.free.2]
  have current : (project j target).current = post.current := by
    simp [project,j,publish]
  refine ⟨j,⟨⟨first,second,pricedLaunch x.sender old.1 sites.free1 one,
    pricedLaunch y.sender fresh.1 free2 two,?_⟩,implementation old d.first one,
    implementation fresh d.second two,deployed,boot.model _ good p.sender.isLt,event,?_,?_,?_,
    rfl,rfl⟩,⟨wide,?_,?_,?_,sites.native,sites.native1,sites.native2,?_⟩⟩
  · rw [launch,ite_eq_left free3,deployed]
  · intro k
    change (project j target).current k = _
    rw [current]
    simp [post,minted,EVM.Storage.State.store,initial]
  · intro k
    simp [j,first,second,publish,initial,sites.first,sites.second,sites.distinct]
  · intro addr n1 n2 n3
    simp [j,first,second,publish,n1,n2,n3]
  · simp [j,publish]
  · simp [j,first,second,publish,sites.first,sites.distinct]
  · simp [j,second,publish,sites.second]
  · refine ⟨stored.valid,?_,?_,stored.reserved⟩
    · intro c hc
      rw [Cell.Matches,current]
      exact stored.rep c hc
    · rw [current]
      exact stored.marker

/-- Empty access lists and the exact three deployment prices. The CREATE
    sequence supplies address derivation and nonce space. The surrounding
    transaction layer supplies signature, fees and predeployment vacancy. -/
theorem launchExact (old : Bare a init paid) (fresh : Bare b init' paid')
    (boot : Boot a proxy d.runtime) (wide : d.wide = true)
    (seq : EVM.Create.Sequence sender nonce d.first d.second target)
    (free1 : vacant l d.first) (free2 : vacant l d.second) (free : vacant l target)
    (good : sender.val ≠ 0) (apart : Apart keys (.balance sender.val))
    (reserved : ∀ c, keys c → tag ≠ c.slot) (safe : tag ≠ balanceSlot sender.val) :
    ∃ j, Flights d target a b init init' proxy paid paid' l
      ⟨sender,paid,[]⟩ ⟨sender,paid',[]⟩
      ⟨sender,price proxy d.runtime sender.val target.val [],[]⟩ j ∧
      Ready d target a b keys j (startBook a sender) := by
  obtain ⟨_,_,_,_,diff,n1,n2,_,_,_,h1,h2,h3⟩ := seq
  have away {addr : Address} (h : 10 < addr.val) : Calls.precompile addr = false := by
    simp [Calls.precompile,Nat.not_le_of_lt h]
  have sites : Placement d target l :=
    ⟨diff,n1,n2,free,free1,free2,away h3,away h1,away h2⟩
  exact launchAll old fresh boot wide sites
    (by change max (base init) paid + 0 ≤ paid; simp [Nat.max_eq_right old.2])
    (by change max (base init') paid' + 0 ≤ paid'; simp [Nat.max_eq_right fresh.2])
    (Nat.le_refl _) good apart reserved safe

end FormalEVM.Token.Fixed.Proxy
