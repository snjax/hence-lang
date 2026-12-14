import FormalEVM.Flash.Live
import FormalEVM.Flash.ClientModel
import FormalEVM.Flash.Deployment
import FormalEVM.Flash.Inactive

namespace FormalEVM.Flash
open World World.Execution World.Calls
open DSL.Examples.Token (bal)
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

def RolledBack (j : State) (f : Frame) :=
  ∃ out, run j f = some out ∧ out.pending = j ∧ out.exit.success = false

structure RepaySpec (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame) : Prop where
  exec : RolledBack j f ∨
    ∃ r a t events, run j f = some r ∧ Repay.Receipt k s j f r a t events
  progress : ∀ {t}, j.depth+1 ≤ 1024 →
    V1.Child s "transferFrom" [f.sender.val,256,arg (Pure.input f) 4] t →
    Repay.reserve ≤ f.gas →
    ∃ r a events, run j f = some r ∧ Repay.Receipt k s j f r a t events ∧
      f.gas ≤ r.gasLeft + Repay.reserve

structure HookSpec (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (n b : Nat) : Prop where
  model : Client.Model n b
  exec : RolledBack j f ∨
    ∃ r u, run j f = some r ∧ Client.Trace k s u (Client.funds j) j f n b r
  progress : ∀ {t u}, V1.Child s "transferFrom" [20,256,n] t →
    V1.Child t "transferFrom" [20,256,b] u → j.depth+2 ≤ 1024 → Client.reserve ≤ f.gas →
    ∃ r, run j f = some r ∧ Client.Trace k s u (Client.funds j) j f n b r ∧
      f.gas ≤ r.gasLeft + Client.reserve

section
variable [ClientSite]

/-- The lender's ledger represents the unique state produced by the DSL.
    Both token balances and all four logs are fixed by the concrete calls. -/
structure Settled (k : Token.Scope) (s z : DSL.State) (j : State) (f : Frame)
    (n : Nat) (w : DSL.State) (out : Outcome) : Prop where
  checked : Client.Complete k s j f n w out
  rep : View.Matches out.pending f (Loan.accrue z n)
  model : ∀ o t, DSL.Examples.Flash.admits "loan" (Loan.request z f.sender.val borrowerId n)
    (Loan.replies (s (bal 256)) (Loan.owed s n)) o t ↔
    o = (Loan.plan borrowerId n (s (bal 256)) (Loan.owed s n)).toOutcome ∧ t = Loan.accrue z n

structure LoanSpec (k : Token.Scope) (s z : DSL.State) (j : State) (f : Frame)
    (n : Nat) : Prop where
  exec : RolledBack j f ∨ ∃ out w, run j f = some out ∧ Settled k s z j f n w out
  progress : Client.Solvent s n → View.fees z + Loan.fee n < EVM.modulus →
    j.depth+3 ≤ 1024 → Client.loanReserve ≤ f.gas →
    ∃ out w, run j f = some out ∧ Settled k s z j f n w out ∧
      f.gas ≤ out.gasLeft + Client.loanReserve
  iff_success : j.depth+3 ≤ 1024 → Client.loanReserve ≤ f.gas →
    ((∃ out, run j f = some out ∧ out.exit.success = true) ↔
      Client.Solvent s n ∧ View.fees z + Loan.fee n < EVM.modulus)

variable {j : State} {f : Frame} {n : Nat} {k : Token.Scope} {s z w : DSL.State}
  {out : Outcome}

private theorem settle (owner : f.owner = 256) (rep : View.Matches j f z)
    (done : Client.Complete k s j f n w out) : Settled k s z j f n w out := by
  refine ⟨done,?_,?_⟩
  · have old : Client.funds j = View.fees z := by
      unfold Client.funds
      rw [← owner]
      exact rep.1
    have head : View.fees (Loan.accrue z n) = View.fees z + Loan.fee n := by
      simp [View.fees,Loan.accrue]
    unfold View.Matches
    rw [head,← old,owner]
    exact ⟨done.tally,done.fits⟩
  · obtain ⟨u,q,receipt,same⟩ := done.model
    have paid : u (bal 256) = Loan.owed s n :=
      (same (.balance 256) done.asset.tracked).trans done.balances.lender
    intro o t
    have h := receipt.dsl z o t
    rw [paid] at h
    simpa only [Loan.settled, Loan.owed,Nat.le_refl,ite_true] using h

theorem loanChecked (profile : Client.Profile k j f)
    (installed : j.ledger.code f.codeAt = code) (ok : Allowed (phaseWord j f) f .loan)
    (asset : Loan.Asset k s j) (rep : View.Matches j f z)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n) :
    LoanSpec k s z j f n := by
  have old : Client.funds j = View.fees z := by
    unfold Client.funds
    rw [← profile.lender]
    exact rep.1
  refine ⟨?_,?_,?_⟩
  · obtain ⟨r,ran,rollback|⟨w,done⟩⟩ := Client.certified profile installed ok asset addr amount
    · exact .inl ⟨r,ran,rollback⟩
    exact .inr ⟨r,w,ran,settle profile.lender rep done⟩
  · rw [← old]
    intro valid fit room funded
    obtain ⟨r,w,ran,done,cost⟩ := Client.progress profile installed ok asset addr amount
      valid fit room funded
    exact ⟨r,w,ran,settle profile.lender rep done,cost⟩
  · rw [← old]
    exact Client.success_iff profile installed ok asset addr amount

end

/-- The two deployment images and every runtime entry. Arbitrary recipients
    use an explicit external contract on the callback. At 20 the proof
    instead executes both sides of the callback with no such premise. -/
structure Implements (creation runtime borrowerInit borrowerCode : EVM.Bytes) : Prop where
  deploy : Proof.Deployment.Price DSL.Examples.Flash creation runtime 60562 151683
  deployBorrower : Proof.Deployment.Price DSL.Examples.FlashClient borrowerInit borrowerCode
    55186 79641
  methods : DSL.Examples.Flash.abi.functions = [.fees,.repay,.loan].map signature
  clientMethod : DSL.Examples.FlashClient.abi.functions = [World.Examples.Flash.onFlash.method]
  unique : ∀ {i : EVM.Input} {m n : Method}, Decodes m i → Decodes n i → m = n
  denied : ∀ {j : State} {f : Frame}, precompile f.codeAt = false →
    j.ledger.code f.codeAt = runtime → (∀ m, ¬ Allowed (phaseWord j f) f m) → Refused j f
  blocked : ∀ {j : State} {f : Frame}, precompile f.codeAt = false →
    j.ledger.code f.codeAt = borrowerCode → ¬ Client.Authorized f → Refused j f
  inactive : ∀ {j : State} {f : Frame}, precompile f.codeAt = false →
    j.ledger.code f.codeAt = borrowerCode → j.ledger.code 256 = runtime → f.owner = 20 →
    ¬(f.readOnly = false ∧ j.ledger.state.transient 256 0 = 20) → RolledBack j f
  fees : ∀ {j : State} {f : Frame} {z : DSL.State}, precompile f.codeAt = false →
    j.ledger.code f.codeAt = runtime → View.Matches j f z →
    Allowed (phaseWord j f) f .fees → View.Spec j f z
  repay : ∀ {k : Token.Scope} {s : DSL.State} {j : State} {f : Frame},
    precompile f.codeAt = false → j.ledger.code f.codeAt = runtime →
    f.owner.val = 256 → Allowed (phaseWord j f) f .repay →
    (Repay.route f).Enabled k s (Repay.prepare j f) → RepaySpec k s j f
  hook : ∀ {k : Token.Scope} {s : DSL.State} {j : State} {f : Frame},
    precompile f.codeAt = false → j.ledger.code f.codeAt = borrowerCode →
    j.ledger.code 256 = runtime → f.owner = 20 → f.readOnly = false →
    j.ledger.state.transient 256 0 = 20 → Loan.Asset k s j → Client.Layout k →
    Client.Authorized f → HookSpec k s j f (arg (Pure.input f) 4) (arg (Pure.input f) 36)
  loan : ∀ {k : Token.Scope} {s z : DSL.State} {j : State} {f : Frame} {n : Nat},
    f.owner = 256 → f.codeAt = 256 → j.ledger.code f.codeAt = runtime →
    j.ledger.code 20 = borrowerCode → Client.Layout k → Allowed (phaseWord j f) f .loan →
    Loan.Asset k s j → View.Matches j f z → arg (Pure.input f) 4 = 20 →
    arg (Pure.input f) 36 = n → LoanSpec k s z j f n
  externalLoan : ∀ {k : Token.Scope} {s : DSL.State} {j : State} {f : Frame}
      {a : Address} {n : Nat},
    precompile f.codeAt = false → j.ledger.code f.codeAt = runtime →
    Allowed (phaseWord j f) f .loan → f.owner.val = 256 → Loan.Asset k s j →
    arg (Pure.input f) 4 = a.val → arg (Pure.input f) 36 = n →
    Token.Move.Layout k 256 a.val → Loan.Supported k s j f a n →
    RolledBack j f ∨ ∃ u q r, run j f = some r ∧ Loan.Receipt k s j f a n u q r

theorem implements : Implements init code Client.init Client.code where
  deploy := deployment
  deployBorrower := Client.deployment
  methods := complete.1
  clientMethod := Client.abi
  unique := unique
  denied := rejected
  blocked := Client.blocked
  inactive := Client.inactive
  fees := View.checked
  repay := by
    intro k s j f native installed owner ok cert
    refine ⟨?_,fun {_} => Repay.live native installed owner ok cert⟩
    exact (Repay.checked native installed owner ok cert).imp_left (Client.abortRun native)
  hook := by
    intro k s j f native installed lender owner rw phase asset keys auth
    have h : Client.Ready k s (Client.funds j) (start j f) :=
      ⟨installed,lender,owner,rw,rfl,phase,asset⟩
    refine ⟨Client.specification (EVM.read_lt 32 _) (EVM.read_lt 32 _),?_,?_⟩
    · exact (Client.checked h keys native auth rfl rfl).imp_left (Client.abortRun native)
    exact fun {_ _} => Client.live h keys native auth rfl rfl
  loan := by
    intro k s z j f n owner target lender borrower keys
    exact loanChecked ⟨owner,target,borrower,keys⟩ lender
  externalLoan := by
    intro k s j f a n native installed ok owner asset addr amount layout supported
    exact (Loan.checked native installed ok owner asset addr amount layout supported).imp_left
      (Client.abortRun native)

end FormalEVM.Flash
