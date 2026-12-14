import FormalEVM.Token.ProxyHistory
import FormalEVM.DSL.TokenSource

namespace FormalEVM.Token.Fixed.Proxy
open World World.Execution Proof.Account.Proxy
set_option maxRecDepth 12000

/-- The stand-alone constructor in each Version is used only as evidence
    for that token's existing conformance theorem. The actual transactions
    use the three distinct constructors below. -/
structure Shipment where
  source : List Nat
  destination : List Nat
  first : Version
  second : Version
  route : Config
  sender : Address
  nonce : Nat
  target : Address
  initFirst : Bytes
  initSecond : Bytes
  initProxy : Bytes
  proxy : Bytes
  firstGas : Nat
  secondGas : Nat
  proxyGas : Nat

structure Checked (p : Shipment) : Prop where
  source : DSL.TokenSource.Translation p.source p.first.spec
  destination : DSL.TokenSource.Translation p.destination p.second.spec
  migration : Migration p.first p.second
  first : Bare p.first p.initFirst p.firstGas
  second : Bare p.second p.initSecond p.secondGas
  boot : Boot p.first p.initProxy p.proxy
  selected : p.route.runtime = p.proxy
  wide : p.route.wide = true
  sequence : EVM.Create.Sequence p.sender p.nonce p.route.first p.route.second p.target
  sender : 10 < p.sender.val
  owner : 10 < p.route.admin.val ∧ p.route.admin ≠ p.route.first ∧
    p.route.admin ≠ p.route.second ∧ p.route.admin ≠ p.target
  safe : tag ≠ balanceSlot p.sender.val
  fee : price p.initProxy p.proxy p.sender.val p.target.val [] = p.proxyGas

def Lifetime (p : Shipment) : Prop :=
  ∀ (l : Calls.Ledger Accounts) (keys : Scope),
    Proof.Account.vacant l p.route.first → Proof.Account.vacant l p.route.second →
    Proof.Account.vacant l p.target → Apart keys (.balance p.sender.val) →
    (∀ c, keys c → tag ≠ c.slot) →
    ∃ j, Flights p.route p.target p.first p.second p.initFirst p.initSecond
      p.initProxy p.firstGas p.secondGas l ⟨p.sender,p.firstGas,[]⟩
      ⟨p.sender,p.secondGas,[]⟩ ⟨p.sender,p.proxyGas,[]⟩ j ∧
      Ready p.route p.target p.first p.second keys j (startBook p.first p.sender) ∧
      ∀ calls : List Invocation, (∀ i ∈ calls, Allowed p.target keys i.frame) →
        ∃ receipts final last, Audit p.route p.target p.first p.second keys calls j
          (startBook p.first p.sender) receipts final last

theorem Checked.lifetime {p : Shipment} (h : Checked p) : Lifetime p := by
  intro l keys free1 free2 free apart reserved
  have boot := h.boot
  have fee := h.fee
  rw [← h.selected] at boot fee
  obtain ⟨j,path,ready⟩ := launchExact h.first h.second boot h.wide h.sequence
    free1 free2 free (Nat.ne_of_gt (Nat.lt_trans (by decide) h.sender)) apart reserved h.safe
  rw [fee] at path
  exact ⟨j,path,ready,fun _ ok => ready.audit h.migration ok⟩

end FormalEVM.Token.Fixed.Proxy
