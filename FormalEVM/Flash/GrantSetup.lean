import FormalEVM.Flash.GrantFunding

namespace FormalEVM.Flash.Demo
open World World.Execution
open DSL.Examples.Token (bal sendNext deployed approveNext limit supply)
open GrantFunding (frame nextState Payment)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

/-- An issuer that funds both parties in two ordinary transfer transactions.
    The layout condition is decidable for each concrete pair of addresses. -/
class Funder [ClientSite] where
  issuer : Address
  nz : issuer.val ≠ 0
  cold : (30 : Address) ≠ issuer
  pool : issuer.val ≠ 256
  client : issuer.val ≠ borrowerId
  check : Token.separated (Creation.cells issuer.val) = true
  cost : (Creation.Request.mk issuer 231713 []).assetPrice ≤ 231713

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
instance (priority := low) defaultFunder : @Funder defaultClient :=
  ⟨42,by decide,by decide,by decide,by decide,by decide +kernel,by decide⟩

def openTx (f : Frame) : Invocation :=
  ⟨f,some {warm := fun a => a == f.sender || a == f.owner}⟩

variable [ClientSite] [g : Funder]

abbrev payer := g.issuer
def lender : Creation.Request := {creator := payer,gas := 157073}
def asset : Creation.Request := {creator := payer,gas := 231713}

theorem separate : Token.separated (Creation.cells payer.val) = true := g.check

theorem funded : Grant.Funded lender asset :=
  ⟨g.nz,separate,by change 157073 + EVM.Deployment.accessFee [] ≤ 157073;decide,g.cost⟩

def keys := Creation.scope payer.val
def initial := Grant.book asset
def supplied := nextState initial payer 256 100
def prepared := nextState supplied payer borrowerSite 5

def poolTx := openTx (frame payer 256 100)
def clientTx := openTx (frame payer borrowerSite 5)

structure Setup (r : Grant.Installed) (p c : Outcome) : Prop where
  deployed : Grant.Certificate lender asset payer r
  pool : Payment keys (poolTx.enter r.world) initial payer 256 100 p
  borrower : Payment keys (clientTx.enter p.pending) supplied payer borrowerSite 5 c
  run : series [poolTx,clientTx] r.world = some ([p,c],c.pending)
  linked : Linked keys c.pending prepared

private theorem minted : initial.token (bal payer.val) = supply := by
  change approveNext (deployed g.issuer.val) borrowerId 256 31 false (bal g.issuer.val) = supply
  rw [approveNext,ite_eq_left ⟨borrowerNZ,by decide,rfl⟩,deployed,ite_eq_right g.nz]
  simp [DSL.replace,limit,bal]

private theorem first : supplied.token = DSL.move initial.token (bal payer.val) (bal 256) 100 := by
  change sendNext initial.token payer.val 256 100 false = _
  exact ite_eq_left ⟨g.nz,by decide,by rw [minted];decide,rfl⟩

private theorem cash : 5 ≤ supplied.token (bal payer.val) := by
  rw [first]
  have diff : 256 ≠ payer.val := Ne.symm g.pool
  simp [DSL.move,DSL.credit,DSL.replace,bal,diff]
  exact (by rw [show initial.token (.field "balance" payer.val) = supply from minted];decide)

theorem setupFrom {r : Grant.Installed} (cert : Grant.Certificate lender asset payer r) :
    ∃ p c, Setup r p c := by
  have layout := Creation.keys separate
  have start : Linked keys (poolTx.enter r.world) initial :=
    cert.fields.opening {warm := fun a => a == payer || a == (30 : Address)}
  obtain ⟨p,pool⟩ := GrantFunding.transfer (who := payer) (a := 256) (n := 100)
    start layout.move g.nz (by decide) (by decide) (by rw [minted];decide)
  have after : Linked keys (clientTx.enter p.pending) supplied :=
    pool.link.opening {warm := fun a => a == payer || a == (30 : Address)}
  obtain ⟨c,client⟩ := GrantFunding.transfer (who := payer) (a := borrowerSite) (n := 5)
    after layout.fund g.nz borrowerNZ (by decide) cash
  refine ⟨p,c,cert,pool,client,?_,client.link⟩
  have one : run (poolTx.enter r.world) poolTx.frame = some p := pool.run
  have two : run (clientTx.enter p.pending) clientTx.frame = some c := client.run
  simp [series,one,two]

theorem setup : ∃ r p c, Setup r p c := by
  obtain ⟨r,cert⟩ := Grant.bootstrap funded payer g.cold
  exact ⟨r,setupFrom cert⟩

theorem balances : prepared.token (bal 256) = 100 ∧ prepared.token (bal borrowerId) = 5 ∧
    prepared.token Client.permit = 31 ∧ View.fees prepared.lender = 0 := by
  have second : prepared.token = DSL.move supplied.token (bal payer.val) (bal borrowerId) 5 := by
    change sendNext supplied.token payer.val borrowerId 5 false = _
    exact ite_eq_left ⟨g.nz,borrowerNZ,cash,rfl⟩
  have start : initial.token =
      DSL.replace (DSL.replace DSL.empty (bal payer.val) supply) Client.permit 31 := by
    change approveNext (deployed g.issuer.val) borrowerId 256 31 false = _
    rw [approveNext,ite_eq_left ⟨borrowerNZ,by decide,rfl⟩,deployed,ite_eq_right g.nz];rfl
  refine ⟨?_,?_,?_,rfl⟩
  all_goals
    rw [second,first,start]
    simp [DSL.move,DSL.credit,DSL.replace,bal,Client.permit,limit,payer,
      g.pool,g.client,borrowerDistinct,poolDistinct,DSL.empty]

end FormalEVM.Flash.Demo
