import FormalEVM.Flash.Client
import FormalEVM.Flash.Loan

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open Loan
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

/-- Concrete code and storage layout only. No semantic assumption about
    a callback's return data, writes, observations or transfers. -/
structure Profile (k : Token.Scope) (j : State) (f : Frame) : Prop where
  lender : f.owner = 256
  target : f.codeAt = 256
  borrower : j.ledger.code borrowerSite = code
  keys : Layout k

variable {k : Token.Scope} {s t u : DSL.State} {n : Nat} {p : Process}
  {f : Frame} {j : State} {r : Outcome}

omit [ClientSite] in
private theorem correctHead (rest : EVM.Bytes) :
    0xcabcb5e8 = EVM.read 4 (EVM.write 4 0xcabcb5e8 ++ rest) := by
  have head (front : EVM.Bytes) :
      EVM.read front.length (front ++ rest) = EVM.read front.length front := by
    induction front with
    | nil => rfl
    | cons _ _ ih => simp [EVM.read, ih]
  have h := head (EVM.write 4 0xcabcb5e8)
  simp only [EVM.write_length,EVM.read_write] at h
  exact (by decide : 0xcabcb5e8 = 0xcabcb5e8 % 256^4).trans h.symm

theorem authorized (owner : p.env.owner = 256) :
    Authorized (callback s borrowerSite n p).child := by
  refine ⟨?_,?_,rfl,congrArg Fin.val owner⟩
  · change EVM.methodID Examples.Flash.onFlash.method.canonical = EVM.read 4
      (EVM.write 4 0xcabcb5e8 ++ (EVM.write 32 n ++ EVM.write 32 (fee n)))
    rw [show EVM.methodID Examples.Flash.onFlash.method.canonical = 0xcabcb5e8 by decide +kernel]
    exact correctHead _
  · change 68 ≤ (EVM.write 4 0xcabcb5e8 ++ (EVM.write 32 n ++ EVM.write 32 (fee n))).length
    simp

def Request (k : Token.Scope) (s t : DSL.State) (j : State) (f : Frame)
    (n : Nat) (p : Process) :=
  ∃ x y events, Read (cash n) k s (primed j f) x ∧
    Sent k s (lending j f n x) borrowerSite n (owed s n) y t events ∧
    p = recipient s j f borrowerSite n x y

private theorem borrowerCode (h : Request k s t j f n p) :
    p.journal.ledger.code = j.ledger.code := by
  obtain ⟨x,y,_,read,sent,rfl⟩ := h
  exact sent.checked.installed.trans read.checked.installed

private theorem underlying (h : Request k s t j f n p) :
    Asset k t p.journal := by
  obtain ⟨x,y,_,_,sent,rfl⟩ := h
  exact sent.asset

def funds (j : State) := j.ledger.state.current 256 0

theorem ready (profile : Profile k j f) (sent : Funded k s j f borrowerSite n p)
    (req : Request k s t j f n p) :
    let call := callback s borrowerSite n p
    Ready k t (funds j) (start call.entry call.child) := by
  let call := callback s borrowerSite n p
  have entry : call.entry = {((opened borrowerSite p).journal.touch borrowerSite) with
      depth := (opened borrowerSite p).journal.depth+1} := Outbound.entry _ _
  have kept : call.entry.ledger.code = p.journal.ledger.code := by rw [entry]; rfl
  have exactOwner : p.env.owner = 256 := sent.owner.trans profile.lender
  have exactTarget : p.env.codeAt = 256 := sent.codeAt.trans profile.target
  refine ⟨?_,?_,rfl,sent.mutable,?_,?_,?_⟩
  · change call.entry.ledger.code borrowerSite = code
    rw [kept,borrowerCode req,profile.borrower]
  · change call.entry.ledger.code 256 = Flash.code
    rw [kept,← exactTarget]
    exact sent.program
  · change call.entry.ledger.state.current 256 0 = funds j
    rw [entry]
    have slot := sent.current
    rw [profile.lender] at slot
    exact congrFun slot 0
  · change call.entry.ledger.state.transient 256 0 = borrowerId
    rw [entry]
    simp [opened,move,Journal.touch,writeTransient,exactOwner]
  · change Asset k t call.entry
    exact (underlying req).move kept (by rw [entry]; rfl)

def Returned (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (n : Nat) (p : Process) (r : Outcome) :=
  let call := callback s borrowerSite n p
  ∃ t u, Request k s t j f n p ∧
    Trace k t u (funds j) call.entry call.child n (fee n) r

theorem executes (profile : Profile k j f) (sent : Funded k s j f borrowerSite n p) :
    let call := callback s borrowerSite n p
    ∃ r, run call.entry call.child = some r ∧ (r.exit.success = true → Returned k s j f n p r) := by
  obtain ⟨x,y,t,events,read,sentToken,same⟩ := sent.prefixCalls
  have req : Request k s t j f n p := ⟨x,y,events,read,sentToken,same⟩
  let call := callback s borrowerSite n p
  have word : n < EVM.modulus := Nat.lt_of_le_of_lt
    (Nat.le_trans sent.enough read.asset.bound) (by decide)
  have principal : arg (Pure.input call.child) 4 = n :=
    Wire.read_word n word (EVM.write 32 (fee n))
  have premium : arg (Pure.input call.child) 36 = fee n := by
    change EVM.read 32 (EVM.write 32 (fee n)) = _
    rw [EVM.read_write,Nat.mod_eq_of_lt (feeWord word)]
  rcases checked (ready profile sent req) profile.keys borrowerNative
    (authorized (s := s) (n := n) (sent.owner.trans profile.lender)) principal premium with stop|⟨r,u,ran,done⟩
  · obtain ⟨r,ran,_,no⟩ := abortRun borrowerNative stop
    exact ⟨r,ran,fun yes => False.elim (Bool.false_ne_true (no.symm.trans yes))⟩
  exact ⟨r,ran,fun _ => ⟨t,u,req,done⟩⟩

theorem Profile.supported (h : Profile k j f) (s : DSL.State) (n : Nat) :
    Supported k s j f borrowerSite n := by
  intro p sent _
  obtain ⟨r,ran,success⟩ := executes h sent
  refine ⟨r,ran,?_,?_⟩
  · intro yes
    obtain ⟨_,_,_,done⟩ := success yes
    rw [h.target]
    exact done.lender
  · intro ok
    obtain ⟨_,u,_,done⟩ := success ok.1
    rw [h.lender]
    exact ⟨done.tally,u,done.asset⟩

theorem verified (profile : Profile k j f)
    (installed : j.ledger.code f.codeAt = Flash.code)
    (ok : Allowed (phaseWord j f) f .loan) (asset : Asset k s j)
    (addr : arg (Pure.input f) 4 = borrowerId) (amount : arg (Pure.input f) 36 = n) :
    V1.Abort (start j f) ∨ ∃ u q r, run j f = some r ∧ Receipt k s j f borrowerSite n u q r := by
  have layout := profile.keys.move
  exact Loan.checked (by rw [profile.target]; rfl) installed ok (congrArg Fin.val profile.lender)
    asset addr amount ⟨layout.dest,layout.source,layout.credit,layout.debit⟩ (profile.supported _ _)

end FormalEVM.Flash.Client
