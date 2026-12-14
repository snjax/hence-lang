import FormalEVM.Flash.History

namespace FormalEVM.Flash
open World World.Execution
open DSL.Examples.Token (bal unlimited)
open Client (permit)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

/-- Independent accounting from calldata and receipt status. The selector
    distinguishes successful reads from successful loans. -/
def billed (price : Nat → Nat) (f : Frame) (r : Outcome) : Nat :=
  if r.exit.success = true ∧ EVM.read 4 f.data = id .loan
  then price (arg (Pure.input f) 36) else 0

def sumBilled (price : Nat → Nat) (calls : List Invocation) (receipts : List Outcome) :=
  ((calls.zip receipts).map fun (i,r) => billed price i.frame r).sum

structure Totals (z last : System) (principal fees : Nat) : Prop where
  tally : View.fees last.lender = View.fees z.lender + fees
  lender : last.token (bal 256) = z.token (bal 256) + fees
  borrower : last.token (bal borrowerId) + fees = z.token (bal borrowerId)
  finite : z.token permit ≠ unlimited →
    last.token permit ≠ unlimited ∧ last.token permit + (principal + fees) = z.token permit
  infinite : z.token permit = unlimited → last.token permit = unlimited
  untouched : ∀ key, key ≠ bal 256 → key ≠ bal borrowerId → key ≠ permit → last.token key = z.token key

variable {k : Token.Scope} {j final : State} {z t last : System} {f : Frame} {r : Outcome}
  {calls : List Invocation} {receipts : List Outcome} {n a m b : Nat}

theorem Totals.zero (z : System) : Totals z z 0 0 :=
  ⟨rfl,rfl,rfl,fun h => ⟨h,rfl⟩,fun h => h,fun _ _ _ _ => rfl⟩

theorem Totals.trans (x : Totals z t n a) (y : Totals t last m b) :
    Totals z last (n+m) (a+b) := by
  refine ⟨?_,?_,?_,?_,fun h => y.infinite (x.infinite h),?_⟩
  · rw [y.tally,x.tally,Nat.add_assoc]
  · rw [y.lender,x.lender,Nat.add_assoc]
  · have := x.borrower
    have := y.borrower
    omega
  · intro finite
    obtain ⟨mid,first⟩ := x.finite finite
    obtain ⟨final,second⟩ := y.finite mid
    exact ⟨final,by omega⟩
  · intro key u v w
    exact (y.untouched key u v w).trans (x.untouched key u v w)

private theorem oneLoan (h : Linked k j z) {w : DSL.State}
    (net : Client.Net z.token w n) : Totals z (z.next n w) n (Loan.fee n) := by
  refine ⟨?_,net.lender,net.borrower,?_,?_,net.untouched⟩
  · simp [System.next,View.fees,Loan.accrue]
  · intro finite
    have max : z.token permit ≤ unlimited := Nat.le_of_lt_succ (h.asset.valid.valid.2 borrowerId 256).1
    have covered := net.covered finite
    change w permit ≠ unlimited ∧ w permit + _ = _
    rw [net.allowance,ite_eq_right finite]
    exact ⟨by omega,Nat.sub_add_cancel covered⟩
  · intro unlimited
    change w permit = _
    rw [net.allowance,ite_eq_left unlimited]

theorem Step.totals (h : Linked k j z) (proof : Step k j z f r t) :
    Totals z t (billed (fun n => n) f r) (billed Loan.fee f r) := by
  cases proof with
  | refused failed _ =>
    simpa [billed,failed] using Totals.zero z
  | view ok _ _ =>
    have head : EVM.read 4 f.data ≠ id .loan := by
      rw [show EVM.read 4 f.data = id .fees from ((fees_iff _).mp ok.1).2.2.symm]
      decide
    simp only [billed,head,and_false,↓reduceIte]
    exact Totals.zero z
  | loan ok _ done =>
    have head : EVM.read 4 f.data = id .loan := ((loan_iff _).mp ok.1).2.2.1.symm
    have yes : r.exit.success = true := by rw [done.checked.reply]; rfl
    simp only [billed,ite_eq_left (And.intro yes head)]
    exact oneLoan h done.checked.balances

theorem aggregate (trace : Explains (Linked k) (Step k) calls j z receipts final last) :
    receipts.length = calls.length ∧
    Totals z last (sumBilled (fun n => n) calls receipts) (sumBilled Loan.fee calls receipts) := by
  induction trace with
  | nil => exact ⟨rfl,Totals.zero _⟩
  | cons _ entry _ proof _ ih =>
    exact ⟨by simp [ih.1],(proof.totals entry).trans ih.2⟩

theorem exactHistory (h : Linked k j z) (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ receipts final last, series calls j = some (receipts,final) ∧
      Explains (Linked k) (Step k) calls j z receipts final last ∧ Linked k final last ∧
      receipts.length = calls.length ∧
      Totals z last (sumBilled (fun n => n) calls receipts) (sumBilled Loan.fee calls receipts) := by
  obtain ⟨rs,l,t,ran,trace,post⟩ := history h ok
  exact ⟨rs,l,t,ran,trace,post,aggregate trace⟩

def readToken (j : State) (key : Token.Cell) := j.ledger.state.current 30 key.slot

structure OnChain (j final : State) (principal fees : Nat) : Prop where
  idle : final.ledger.state.transient 256 0 = 0
  tally : Client.funds final = Client.funds j + fees
  lender : readToken final (.balance 256) = readToken j (.balance 256) + fees
  borrower : readToken final (.balance borrowerId) + fees = readToken j (.balance borrowerId)
  finite : readToken j (.allowance borrowerId 256) ≠ unlimited →
    readToken final (.allowance borrowerId 256) + (principal + fees) = readToken j (.allowance borrowerId 256)
  infinite : readToken j (.allowance borrowerId 256) = unlimited →
    readToken final (.allowance borrowerId 256) = unlimited

theorem Totals.physical (exactFees : Totals z last n a) (before : Linked k j z)
    (after : Linked k final last) : OnChain j final n a := by
  have agency : readToken j (.allowance borrowerId 256) = z.token permit :=
    before.asset.rep _ before.keys.allowance
  have left : readToken final (.allowance borrowerId 256) = last.token permit :=
    after.asset.rep _ after.keys.allowance
  refine ⟨after.idle,by rw [after.rep,before.rep,exactFees.tally],?_,?_,?_,?_⟩
  · rw [show readToken j (.balance 256) = z.token (bal 256) from before.asset.rep _ before.asset.tracked,
      show readToken final (.balance 256) = last.token (bal 256) from after.asset.rep _ after.asset.tracked]
    exact exactFees.lender
  · rw [show readToken j (.balance borrowerId) = z.token (bal borrowerId) from before.asset.rep _ before.keys.move.source,
      show readToken final (.balance borrowerId) = last.token (bal borrowerId) from after.asset.rep _ after.keys.move.source]
    exact exactFees.borrower
  · rw [agency,left]
    exact fun finite => (exactFees.finite finite).2
  · rw [agency,left]
    exact exactFees.infinite

theorem physicalHistory (h : Linked k j z) (ok : ∀ i ∈ calls, Supported i.frame) :
    ∃ receipts final, series calls j = some (receipts,final) ∧
      receipts.length = calls.length ∧
      OnChain j final (sumBilled (fun n => n) calls receipts) (sumBilled Loan.fee calls receipts) := by
  obtain ⟨rs,l,_,ran,_,post,count,totals⟩ := exactHistory h ok
  exact ⟨rs,l,ran,count,totals.physical h post⟩

end FormalEVM.Flash
