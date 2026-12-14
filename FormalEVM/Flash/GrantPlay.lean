import FormalEVM.Flash.GrantSetup

namespace FormalEVM.Flash.Demo
open World World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 580000

def ask (n : Nat) : Invocation := openTx
  ⟨256,256,42,0,EVM.write 4 (id .loan) ++ EVM.write 32 20 ++ EVM.write 32 n,
    Client.loanReserve,false⟩

def Wire (n : Nat) :=
  let i := Pure.input (ask n).frame
  68 ≤ i.data.length ∧ EVM.read 4 i.data = id .loan ∧
    arg i 4 = 20 ∧ arg i 36 = n

variable {n : Nat} {j : State} {z : System} {out : Outcome}

private theorem admit (w : Wire n) : Allowed 0 (ask n).frame .loan := by
  obtain ⟨length,selector,recipient,_⟩ := w
  refine ⟨(loan_iff _).mpr ⟨rfl,length,selector.symm,?_⟩,rfl,.inr rfl⟩
  rw [recipient]; decide

private theorem enter (h : Linked keys j z) (n : Nat) :
    Linked keys ((ask n).enter j) z :=
  h.opening {warm := fun a => a == (42 : Address) || a == (256 : Address)}

structure Played (j : State) (z : System) (n : Nat) (r : Outcome) (t : System) : Prop where
  run : Execution.run ((ask n).enter j) (ask n).frame = some r
  success : r.exit.success = true
  loan : ∃ w, Settled keys z.token z.lender ((ask n).enter j) (ask n).frame n w r
  post : Linked keys r.pending t
  delta : Totals z t n (Loan.fee n)

theorem play (h : Linked keys j z) (w : Wire n)
    (ready : Client.Solvent z.token n) (fits : View.fees z.lender + Loan.fee n < EVM.modulus) :
    ∃ r t, Played j z n r t := by
  have active := enter h n
  have ok : Allowed (phaseWord ((ask n).enter j) (ask n).frame) (ask n).frame .loan := admit w
  have check : LoanSpec keys z.token z.lender ((ask n).enter j) (ask n).frame n :=
    loanChecked ⟨rfl,rfl,active.borrower,active.keys⟩ active.lender ok active.asset
      ⟨active.rep,active.bound⟩ w.2.2.1 w.2.2.2
  obtain ⟨r,book,ran,loan,_⟩ := check.progress ready fits (by change 0+3 ≤ 1024; decide) (Nat.le_refl _)
  have yes : r.exit.success = true := by rw [loan.checked.reply];rfl
  obtain ⟨a,t,other,step,after⟩ :=
    single (f := (ask n).frame) active (.lender rfl rfl (fun _ => w.2.2.1))
  have same := Option.some.inj (other.symm.trans ran)
  subst a
  have totals := step.totals active
  have head : EVM.read 4 (ask n).frame.data = id .loan := w.2.1
  simp only [billed,ite_eq_left (And.intro yes head),w.2.2.2] at totals
  exact ⟨r,t,ran,yes,⟨book,loan⟩,after,totals⟩

structure Refused (j : State) (n : Nat) (r : Outcome) : Prop where
  run : Execution.run ((ask n).enter j) (ask n).frame = some r
  rollback : r.pending = (ask n).enter j
  failure : r.exit.success = false

theorem refuse (h : Linked keys j z) (w : Wire n)
    (short : z.token Client.permit < n + Loan.fee n) :
    ∃ r, Refused j n r ∧ Linked keys r.pending z := by
  have active := enter h n
  have ok : Allowed (phaseWord ((ask n).enter j) (ask n).frame) (ask n).frame .loan := admit w
  obtain ⟨r,ran,restored,no⟩ := Client.rejected
    ⟨rfl,rfl,active.borrower,active.keys⟩ active.lender ok active.asset w.2.2.1 w.2.2.2
      (fun permitted => Nat.not_le_of_gt short permitted.1.allowed)
  exact ⟨r,⟨ran,restored,no⟩,by rw [restored];exact active⟩

end FormalEVM.Flash.Demo
