import FormalEVM.Flash.Totals
import FormalEVM.Token.Scope

namespace FormalEVM.Flash.Creation
open World World.Execution EVM.Deployment
open DSL.Examples.Token (deployed unlimited)
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

section
variable [ClientSite]

def cells (creator : Nat) : List Token.Cell :=
  [.balance creator,.balance borrowerId,.balance 256,.allowance borrowerId 256]

def scope (creator : Nat) := Token.tracked (cells creator)

structure Keys (creator : Nat) : Prop where
  minted : Token.Apart (scope creator) (.balance creator)
  move : Token.Move.Layout (scope creator) creator 256
  fund : Token.Move.Layout (scope creator) creator borrowerId
  keys : Client.Layout (scope creator)

theorem keys {creator : Nat} (check : Token.separated (cells creator) = true) : Keys creator := by
  have minted : scope creator (.balance creator) := .head _
  have client : scope creator (.balance borrowerId) := .tail _ (.head _)
  have pool : scope creator (.balance 256) := .tail _ (.tail _ (.head _))
  have permit : scope creator (.allowance borrowerId 256) := .tail _ (.tail _ (.tail _ (.head _)))
  have sep := @Token.separated_sound _ check
  exact ⟨sep minted,⟨minted,pool,sep minted,sep pool⟩,⟨minted,client,sep minted,sep client⟩,
    ⟨⟨client,pool,sep client,sep pool⟩,permit,sep permit⟩⟩

end

structure Request where
  creator : Address
  gas : Nat
  access : AccessList := []

def Request.deploy (r : Request) (image : EVM.Bytes) (addr : Nat) :=
  EVM.Deployment.run image r.creator.val addr 0 r.gas r.access

def Request.assetPrice (r : Request) := Token.Creation.deployGas r.creator.val 30 r.access

theorem installPrice {c : DSL.Contract} {image runtime : EVM.Bytes} {intrinsic total : Nat}
    (price : Proof.Deployment.Price c image runtime intrinsic total)
    (ordered : intrinsic ≤ total) (r : Request) (addr : Nat)
    (funded : total + accessFee r.access ≤ r.gas) :
    r.deploy image addr = .created runtime (initial addr r.access) (total + accessFee r.access) ∧
    c.initializes r.creator.val [] {result := .success 0} DSL.empty := by
  refine ⟨?_,(price.initSpec r.creator.val (by
    simp [DSL.Ty.fits,r.creator.isLt]) _ _).mpr ⟨rfl,rfl⟩⟩
  rw [Request.deploy,price.receipt,ite_eq_left rfl,install,ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The three addresses are supplied independently of CREATE-address derivation.
    Persistent code and storage (including the token mint) are carried over.
    Warmth, transient state, refunds and logs start a new transaction. -/
def activate (lender asset client : Receipt) : Option State :=
  match lender,asset,client with
  | .created p s _, .created a t _, .created b u _ =>
    let storage := fun who : Address =>
      if who = 256 then s.current else if who = 30 then t.current
      else if who = 20 then u.current else fun _ => 0
    let image := fun who : Address =>
      if who = 256 then p else if who = 30 then a else if who = 20 then b else []
    let nonce := fun who : Address => if who = 256 ∨ who = 30 ∨ who = 20 then 1 else 0
    some {ledger := {state := {current := storage, original := storage}, code := image, nonce}}
  | _, _, _ => none

def model (asset : Request) : System := ⟨DSL.empty,deployed asset.creator.val⟩

structure Ready (lender asset client : Request) : Prop where
  nz : asset.creator.val ≠ 0
  check : Token.separated (cells asset.creator.val) = true
  pool : 151683 + accessFee lender.access ≤ lender.gas
  token : asset.assetPrice ≤ asset.gas
  borrower : 79641 + accessFee client.access ≤ client.gas

def fresh (lender asset client : Request) :=
  activate (lender.deploy init 256) (asset.deploy Token.init 30) (client.deploy Client.init 20)

private theorem noApproval {j : State} {asset : Request}
    (nz : asset.creator.val ≠ 0)
    (link : Linked (scope asset.creator.val) j (model asset)) :
    readToken j (.allowance 20 256) = 0 := by
  have permit := link.asset.rep _ link.keys.allowance
  unfold Token.Cell.Matches at permit
  rw [show readToken j (.allowance 20 256) =
      (model asset).token (Token.Cell.allowance 20 256).key from permit]
  simp [Token.Cell.key,model,deployed,nz,DSL.Examples.Token.bal,DSL.Examples.Token.limit,
    DSL.replace,DSL.empty]

/-- The plain client constructor does not approve the lender. It establishes
    safety for every history, but cannot complete any loan from this state. -/
theorem bootstrap {lender asset client : Request} (ok : Ready lender asset client) :
    ∃ j, fresh lender asset client = some j ∧ Linked (scope asset.creator.val) j (model asset) ∧
      j.ledger.state.original = j.ledger.state.current ∧
      (∀ who slot, j.ledger.state.transient who slot = 0) ∧
      j.ledger.state.logs = [] ∧ j.ledger.state.refund = 0 ∧ j.depth = 0 ∧
      readToken j (.allowance 20 256) = 0 := by
  have layout := keys ok.check
  obtain ⟨l,_⟩ := installPrice deployment (by decide) lender 256 ok.pool
  obtain ⟨c,_⟩ := installPrice Client.deployment (by decide) client 20 ok.borrower
  obtain ⟨t,_,reachable,_,rep⟩ :=
    Token.Creation.ready _ 30 _ _ (scope asset.creator.val) ok.nz asset.creator.isLt ok.token
  unfold fresh Request.deploy at *
  rw [l,t,c]
  refine ⟨_,rfl,?_,rfl,fun _ _ => rfl,rfl,rfl,rfl,?_⟩
  all_goals try apply noApproval ok.nz
  all_goals exact ⟨rfl,rfl,⟨rfl,reachable,fun k m => rep.mpr layout.minted k m,
    layout.keys.move.dest⟩,layout.keys,rfl,rfl,by change 0 < EVM.modulus;decide⟩

theorem noLoans {lender asset client : Request} {calls : List Invocation}
    (ok : Ready lender asset client) (allowed : ∀ i ∈ calls, Supported i.frame) :
    ∃ j receipts final, fresh lender asset client = some j ∧
      series calls j = some (receipts,final) ∧
      OnChain j final 0 0 ∧ sumBilled (fun n => n) calls receipts = 0 ∧
      sumBilled Loan.fee calls receipts = 0 := by
  obtain ⟨j,activated,h,_,_,_,_,_,zero⟩ := bootstrap ok
  obtain ⟨rs,w,ran,_,post⟩ := physicalHistory h allowed
  change readToken j (.allowance borrowerId 256) = 0 at zero
  have finite := post.finite (by rw [zero]; decide)
  rw [zero] at finite
  have no : sumBilled (fun n => n) calls rs = 0 := by omega
  have fees : sumBilled Loan.fee calls rs = 0 := by omega
  rw [no,fees] at post
  exact ⟨j,rs,w,activated,ran,post,no,fees⟩

end FormalEVM.Flash.Creation
