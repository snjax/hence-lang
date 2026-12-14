import FormalEVM.Flash.ClientLive
import FormalEVM.Flash.FundLive

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
open Loan
open DSL.Examples.Token (bal)
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

variable {k : Token.Scope} {s t v u : DSL.State} {j : State} {f : Frame}
  {n : Nat} {p : Process} {r : Outcome}

private theorem borrowerLive (profile : Profile k j f) (sent : Funded k s j f borrowerSite n p)
    (req : Request k s t j f n p) (word : n < EVM.modulus)
    (one : V1.Child t "transferFrom" [borrowerId,256,n] v)
    (two : V1.Child v "transferFrom" [borrowerId,256,fee n] u)
    (room : p.journal.depth + 3 ≤ 1024) (funded : 93000 ≤ p.env.gas) :
    let call := callback s borrowerSite n p
    ∃ r, run call.entry call.child = some r ∧
      Trace k t u (funds j) call.entry call.child n (fee n) r ∧
      call.child.gas ≤ r.gasLeft + reserve := by
  let call := callback s borrowerSite n p
  have principal : arg (Pure.input call.child) 4 = n :=
    Wire.read_word n word (EVM.write 32 (fee n))
  have premium : arg (Pure.input call.child) 36 = fee n := by
    change EVM.read 32 (EVM.write 32 (fee n)) = _
    rw [EVM.read_write,Nat.mod_eq_of_lt (feeWord word)]
  have depth : call.entry.depth+2 ≤ 1024 := by
    unfold call callback
    rw [Outbound.entry]; exact room
  have gas : reserve ≤ call.child.gas :=
    (hook borrowerSite n (owed s n)).budgeted (opened borrowerSite p) reserve
      (by change 91996 ≤ p.env.gas - 180; omega)
  exact live (ready profile sent req) profile.keys borrowerNative
    (authorized (s := s) (n := n) (sent.owner.trans profile.lender)) principal premium one two depth gas

/-- Resume the lender after the concrete borrower returns. The call tree
    includes a denied STATICCALL and two separate repayment CALLs, each
    with its own token CALL. -/
theorem invokeLive (profile : Profile k j f) (sent : Funded k s j f borrowerSite n p)
    (req : Request k s t j f n p) (word : n < EVM.modulus)
    (one : V1.Child t "transferFrom" [borrowerId,256,n] v)
    (two : V1.Child v "transferFrom" [borrowerId,256,fee n] u)
    (room : p.journal.depth + 3 ≤ 1024) (funded : 93000 ≤ p.env.gas) :
    ∃ r, Loan.Returned k s j f borrowerSite n p r u ∧
      p.env.gas ≤ (recheck s borrowerSite n p r).env.gas + 90965 ∧
      (recheck s borrowerSite n p r).journal.depth = p.journal.depth := by
  let c := hook borrowerSite n (owed s n)
  let op := opened borrowerSite p
  obtain ⟨r,ran,trace,used⟩ := borrowerLive profile sent req word one two room funded
  have ok : c.Accepted r.exit := by
    rw [trace.exit]
    exact ⟨rfl,by change 32 ≤ (EVM.write 32 1).length; simp,
      fun _ => by change EVM.read 32 (EVM.write 32 1) = 1; decide⟩
  have kept : r.pending.ledger.code op.env.codeAt = Flash.code := by
    rw [show op.env.codeAt = 256 from sent.codeAt.trans profile.target]
    exact trace.lender
  have opGas : op.env.gas = p.env.gas-180 := rfl
  obtain ⟨path,left⟩ := Outbound.live (c := c) (p := op) (r := r) sent.program
    (by change p.journal.depth + 1 ≤ 1024; omega) ran kept ok 88000 used (by omega)
  let q := c.after op r
  change _ ≤ q.env.gas + (88000+2641) at left
  have journal : q.journal = {r.pending with depth := p.journal.depth} :=
    c.journal op r ok
  have installed : image q = Flash.code := by rw [image,journal]; exact kept
  have cpu : q.cpu = ⟨342,[],c.output 1⟩ :=
    returnedCPU (c := c) (p := op) (x := r) rfl (ok.2.2 rfl)
  have writable : q.env.readOnly = false := sent.mutable
  have prefixPath := sent.path.trans path
  have done := (closeGate (a := borrowerSite) (n := n) (due := owed s n)
      installed writable cpu).path (by omega)
  obtain ⟨phase,sender,_,_,_,request⟩ := exposed borrowerSite n (owed s n) p word sent.mutable
  refine ⟨r,⟨ran,phase,sender.trans sent.owner,request,ok,?_,?_,installed,
    prefixPath.trans done⟩,?_,rfl⟩
  · apply trace.asset.move
    · change q.journal.ledger.code = _
      rw [journal]
    · change q.journal.ledger.state.current 30 = _
      rw [journal]
  · change q.journal.ledger.state.current f.owner 0 = _
    rw [journal,profile.lender]
    exact trace.tally
  · change p.env.gas ≤ q.env.gas - 144 + 90965
    omega

omit [ClientSite] in
theorem reconcileLive {a : Address} (sent : Funded k s j f a n p) (done : Loan.Returned k s j f a n p r u)
    (room : (recheck s a n p r).journal.depth + 1 ≤ 1024)
    (funded : 5000 ≤ (recheck s a n p r).env.gas) :
    ∃ q, Reconciled k s j f a n u q ∧
      (recheck s a n p r).env.gas ≤ q.env.gas + 4914 := by
  let c := received n (owed s n)
  let op := recheck s a n p r
  obtain ⟨y,read,left⟩ := queryLive (c := c) (p := op) done.installed done.asset rfl
    (wireReceived _ _ _) rfl room funded
  have h₀ : FrameOf (opened a p) p.env := ⟨rfl,rfl,sent.mutable,rfl⟩
  have h₁ := h₀.after (hook a n (owed s n)) r
  have h : FrameOf op p.env := ⟨h₁.owner,h₁.codeAt,h₁.mutable,h₁.input⟩
  have endFrame := h.after c y
  refine ⟨c.after op y,⟨⟨p,r,y,sent,done,read,rfl⟩,done.path.trans read.checked.2.2,?_,?_,
    endFrame.owner.trans sent.owner,endFrame.mutable,endFrame.arg sent.argument,read.asset,?_⟩,left⟩
  · exact read.checked.program done.installed
  · exact returnedCPU (c := c) (p := op) (x := y) rfl read.amount
  · exact (congrFun (congrFun read.current f.owner) 0).trans done.unchanged

end FormalEVM.Flash.Client
