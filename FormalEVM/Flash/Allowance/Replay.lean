import FormalEVM.Flash.Allowance.History

namespace FormalEVM.Flash.Allowance
open World World.Execution
open DSL.Examples.Token (supply unlimited bal)
open Demo (Funder keys ask)
open Loan (fee)
set_option maxRecDepth 16000
set_option maxHeartbeats 750000

/-- The entire arithmetic input for the next decision, in token base units. -/
structure Ledger where
  pool : Nat
  borrower : Nat
  allowance : Nat
  fees : Nat
  deriving DecidableEq, Repr

def Ledger.accepts (s : Ledger) (amount : Nat) : Bool :=
  amount != 0 && amount ≤ s.pool && fee amount ≤ s.borrower &&
    amount + fee amount ≤ s.allowance && s.fees + fee amount < EVM.modulus

def Ledger.paid (s : Ledger) (amount : Nat) : Ledger :=
  let f := fee amount
  ⟨s.pool + f, s.borrower - f,
   if s.allowance = unlimited then unlimited else s.allowance - (amount + f), s.fees + f⟩

def Ledger.after (s : Ledger) (amount : Nat) :=
  if s.accepts amount then s.paid amount else s

/-- A small executable reference calculation, independent of EVM execution. -/
def forecast : Ledger → List Nat → List (Bool × Ledger)
  | _, [] => []
  | s, a :: rest => (s.accepts a,s.after a) :: forecast (s.after a) rest

variable [ClientSite]

def project (z : System) : Ledger :=
  ⟨z.token (bal 256),z.token (bal borrowerId),z.token Client.permit,View.fees z.lender⟩

def measure (r : Outcome) : Bool × Ledger :=
  let j := r.pending
  (r.exit.success,⟨readToken j (.balance 256),readToken j (.balance borrowerId),
    readToken j (.allowance borrowerId 256),Client.funds j⟩)

private theorem accepts (z : System) (a : Nat) :
    (project z).accepts a = true ↔
    Client.Solvent z.token a ∧ View.fees z.lender + fee a < EVM.modulus := by
  simp only [Ledger.accepts,project,Bool.and_eq_true,bne_iff_ne]
  exact ⟨fun ⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩ =>
    ⟨⟨p,of_decide_eq_true q,of_decide_eq_true r,of_decide_eq_true s⟩,of_decide_eq_true t⟩,fun ⟨h,t⟩ =>
    ⟨⟨⟨⟨h.positive,decide_eq_true h.cash⟩,decide_eq_true h.premium⟩,decide_eq_true h.allowed⟩,
      decide_eq_true t⟩⟩

private theorem charge {z t : System} {a : Nat} (net : Totals z t a (fee a)) :
    project t = (project z).paid a := by
  have left : t.token Client.permit =
      if z.token Client.permit = unlimited then unlimited else z.token Client.permit - (a + fee a) := by
    split
    · next full => exact net.infinite full
    · next finite => have := (net.finite finite).2;omega
  have cash : t.token (bal borrowerId) = z.token (bal borrowerId) - fee a := by
    have := net.borrower
    omega
  simp only [project,Ledger.paid,net.lender,cash,left,net.tally]
  rfl

variable [Funder] {z : System} {j : State} {a : Nat}

private theorem one (before : Linked keys j z) (word : a < EVM.modulus) :
    ∃ out t, run ((ask a).enter j) (ask a).frame = some out ∧
      Linked keys out.pending t ∧ out.exit.success = (project z).accepts a ∧
      project t = (project z).after a := by
  have w := Demo.wire word
  by_cases yes : (project z).accepts a = true
  · obtain ⟨ready,fits⟩ := (accepts _ _).mp yes
    obtain ⟨r,t,done⟩ := Demo.play before w ready fits
    exact ⟨r,t,done.run,done.post,done.success.trans yes.symm,
      by rw [Ledger.after,ite_eq_left yes];exact charge done.delta⟩
  · have active : Linked keys ((ask a).enter j) z :=
      before.opening {warm := fun b => b == Demo.payer || b == (256 : Address)}
    have ok : Allowed (phaseWord ((ask a).enter j) (ask a).frame) (ask a).frame .loan := by
      obtain ⟨length,selector,recipient,_⟩ := w
      refine ⟨(loan_iff _).mpr ⟨rfl,length,selector.symm,?_⟩,rfl,.inr rfl⟩
      rw [recipient,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt borrowerBound]
    obtain ⟨r,ran,rollback,no⟩ := Client.rejected ⟨rfl,rfl,active.borrower,active.keys⟩
      active.lender ok active.asset w.2.2.1 w.2.2.2 (by rw [active.rep];exact mt (accepts z a).mpr yes)
    exact ⟨r,z,ran,by rw [rollback];exact active,by simp [no,yes],by rw [Ledger.after,ite_eq_right yes]⟩

private theorem observed {r : Outcome} (l : Linked keys r.pending z) :
    measure r = (r.exit.success,project z) := by
  have cash : readToken r.pending (.balance 256) = z.token (bal 256) :=
    l.asset.rep _ l.asset.tracked
  have funds : readToken r.pending (.balance borrowerId) = z.token (bal borrowerId) :=
    l.asset.rep _ l.keys.move.source
  have left : readToken r.pending (.allowance borrowerId 256) = z.token Client.permit :=
    l.asset.rep _ l.keys.allowance
  rw [measure,project,cash,funds,left,l.rep]

private theorem predictions {amounts : List Nat} {rs : List Outcome} {last : State}
    (before : Linked keys j z) (words : ∀ a ∈ amounts, a < EVM.modulus)
    (ran : series (amounts.map ask) j = some (rs,last)) :
    rs.map measure = forecast (project z) amounts := by
  induction amounts generalizing rs j z with
  | nil =>
    simp [series] at ran
    simp [← ran.1,forecast]
  | cons a rest ih =>
    obtain ⟨r,t,head,post,success,book⟩ := one before (words a (.head _))
    rw [List.map_cons,series,head] at ran
    simp only [bind,Option.bind] at ran
    cases tail : series (rest.map ask) r.pending with
    | none => rw [tail] at ran;contradiction
    | some pair =>
      obtain ⟨more,final⟩ := pair
      rw [tail] at ran
      cases ran
      rw [List.map_cons,forecast,observed post,success,ih post (fun b m => words _ (.tail a m)) tail,book]

/-- One instantiation certifies the actual statuses and all four quantities
    after *each* transaction, including rejected and unlimited-approval cases.
    Loan calls here use the proven gas reserve and canonical ABI encoding. -/
theorem replay {n x y : Nat} {amounts : List Nat} (word : n < EVM.modulus) (fits : x + y ≤ supply)
    (words : ∀ a ∈ amounts, a < EVM.modulus) :
    ∃ r p c rs last t, Receipt n x y (amounts.map ask) r p c rs last t ∧
      rs.map measure = forecast ⟨x,y,n,0⟩ amounts := by
  have ok : ∀ i ∈ amounts.map ask, Supported i.frame := by
    intro i mem
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
    exact .lender rfl rfl (fun _ => (Demo.wire (words v h)).2.2.1)
  obtain ⟨r,p,c,rs,last,t,receipt⟩ := history word fits ok
  obtain ⟨pool,cash,limit,fees⟩ := balances n x y fits
  refine ⟨r,p,c,rs,last,t,receipt,?_⟩
  rw [predictions receipt.activation.linked words receipt.body,project,pool,cash,limit,fees]

end FormalEVM.Flash.Allowance
