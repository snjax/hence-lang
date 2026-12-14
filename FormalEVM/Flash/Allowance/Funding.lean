import FormalEVM.Flash.Allowance.Boot
import FormalEVM.Flash.GrantSetup

namespace FormalEVM.Flash.Allowance
open World World.Execution
open DSL.Examples.Token (bal sendNext deployed approveNext limit supply)
open GrantFunding (frame nextState Payment)
open Demo (Funder payer lender asset keys openTx)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

variable [ClientSite] [g : Funder] (n x y : Nat)

def initial := book n asset
def supplied := nextState (initial n) payer 256 x
def prepared := nextState (supplied n x) payer borrowerSite y

def poolTx := openTx (frame payer 256 x)
def clientTx := openTx (frame payer borrowerSite y)

/-- The issuer transfers x to the lender and y to the borrower in separate
    transactions. Neither balance nor the allowance is assumed at entry. -/
structure Setup (n x y : Nat) (r : Grant.Installed) (p c : Outcome) : Prop where
  deployed : Certificate n lender asset payer r
  pool : Payment keys ((poolTx x).enter r.world) (initial n) payer 256 x p
  borrower : Payment keys ((clientTx y).enter p.pending) (supplied n x) payer borrowerSite y c
  run : series [poolTx x,clientTx y] r.world = some ([p,c],c.pending)
  linked : Linked keys c.pending (prepared n x y)

private theorem start : (initial n).token =
    DSL.replace (DSL.replace DSL.empty (bal payer.val) supply) Client.permit n := by
  change approveNext (deployed g.issuer.val) borrowerId 256 n false = _
  rw [approveNext,ite_eq_left ⟨borrowerNZ,by decide,rfl⟩,deployed,ite_eq_right g.nz];rfl

private theorem minted : (initial n).token (bal payer.val) = supply := by
  simp [start,DSL.replace,Client.permit,limit,bal]

private theorem first (fits : x ≤ supply) :
    (supplied n x).token = DSL.move (initial n).token (bal payer.val) (bal 256) x := by
  change sendNext (initial n).token payer.val 256 x false = _
  exact ite_eq_left ⟨g.nz,by decide,by rw [minted];exact fits,rfl⟩

private theorem cash (fits : x + y ≤ supply) : y ≤ (supplied n x).token (bal payer.val) := by
  rw [first n x (by omega),start]
  have diff : 256 ≠ payer.val := Ne.symm g.pool
  simp [DSL.move,DSL.credit,DSL.replace,bal,Client.permit,limit,diff]
  omega

theorem setupFrom {r : Grant.Installed} (cert : Certificate n lender asset payer r)
    (fits : x + y ≤ supply) : ∃ p c, Setup n x y r p c := by
  have layout := Creation.keys Demo.separate
  have space : supply < EVM.modulus := by decide
  have before : Linked keys ((poolTx x).enter r.world) (initial n) :=
    cert.fields.opening {warm := fun a => a == payer || a == (30 : Address)}
  obtain ⟨p,pool⟩ := GrantFunding.transfer (who := payer) (a := 256) (n := x)
    before layout.move g.nz (by decide) (by omega) (by rw [minted];omega)
  have after : Linked keys ((clientTx y).enter p.pending) (supplied n x) :=
    pool.link.opening {warm := fun a => a == payer || a == (30 : Address)}
  obtain ⟨c,client⟩ := GrantFunding.transfer (who := payer) (a := borrowerSite) (n := y)
    after layout.fund g.nz borrowerNZ (by omega) (cash n x y fits)
  refine ⟨p,c,cert,pool,client,?_,client.link⟩
  have one : run ((poolTx x).enter r.world) (poolTx x).frame = some p := pool.run
  have two : run ((clientTx y).enter p.pending) (clientTx y).frame = some c := client.run
  simp [series,one,two]

theorem setup (word : n < EVM.modulus) (fits : x + y ≤ supply) :
    ∃ r p c, Setup n x y r p c := by
  obtain ⟨r,cert⟩ := bootstrap n word Demo.funded payer g.cold
  exact ⟨r,setupFrom n x y cert fits⟩

theorem balances (fits : x + y ≤ supply) :
    (prepared n x y).token (bal 256) = x ∧ (prepared n x y).token (bal borrowerId) = y ∧
    (prepared n x y).token Client.permit = n ∧ View.fees (prepared n x y).lender = 0 := by
  have second : (prepared n x y).token =
      DSL.move (supplied n x).token (bal payer.val) (bal borrowerId) y := by
    change sendNext (supplied n x).token payer.val borrowerId y false = _
    exact ite_eq_left ⟨g.nz,borrowerNZ,cash n x y fits,rfl⟩
  refine ⟨?_,?_,?_,rfl⟩
  all_goals
    rw [second,first n x (by omega),start]
    simp [DSL.move,DSL.credit,DSL.replace,bal,Client.permit,limit,payer,
      g.pool,g.client,borrowerDistinct,poolDistinct,DSL.empty]

end FormalEVM.Flash.Allowance
