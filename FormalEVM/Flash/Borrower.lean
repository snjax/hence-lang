import FormalEVM.Flash.Funding
import FormalEVM.World.Metered

namespace FormalEVM.Flash.Loan
open World World.Execution World.Calls
open DSL.Examples.Token (bal)
set_option maxRecDepth 12000
set_option maxHeartbeats 720000

def callback (s : DSL.State) (a : Address) (n : Nat) (p : Process) :=
  (hook a n (owed s n)).ticket (opened a p)

/-- An ABI-only callback has no assumed return value, balance delta or
    repayment obligation. These are execution coverage and frame conditions.
    They are needed because the machine and the token key scope are partial.
    No conditions are imposed on calls which fail to enter. -/
def Supported (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (a : Address) (n : Nat) :=
  ∀ p, Funded k s j f a n p →
    beginCall ((hook a n (owed s n)).atCall (opened a p)) = .entered (callback s a n p) →
    let t := callback s a n p
    ∃ r, run t.entry t.child = some r ∧
      (r.exit.success = true → r.pending.ledger.code f.codeAt = code) ∧
      ((hook a n (owed s n)).Accepted r.exit →
        r.pending.ledger.state.current f.owner 0 = j.ledger.state.current f.owner 0 ∧
        ∃ u, Asset k u r.pending)

def recheck (s : DSL.State) (a : Address) (n : Nat) (p : Process) (r : Outcome) :=
  shut ((hook a n (owed s n)).after (opened a p) r)

structure Returned (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (a : Address) (n : Nat) (p : Process) (r : Outcome) (u : DSL.State) : Prop where
  call : run (callback s a n p).entry (callback s a n p).child = some r
  allowed : phaseWord (callback s a n p).entry p.env = a.val
  sender : (callback s a n p).child.sender = f.owner
  request : Wire.request Wire.ethereum Examples.Flash.onFlash {args := [a.val,n]} =
      some ⟨a,(callback s a n p).child.data,.call 0⟩
  accepted : (hook a n (owed s n)).Accepted r.exit
  asset : Asset k u (recheck s a n p r).journal
  unchanged : (recheck s a n p r).journal.ledger.state.current f.owner 0 =
    j.ledger.state.current f.owner 0
  installed : image (recheck s a n p r) = code
  path : Path (start j f) ((received n (owed s n)).atCall (recheck s a n p r))

variable {k : Token.Scope} {s u : DSL.State} {j : State} {f : Frame}
  {a : Address} {n : Nat} {p : Process} {r : Outcome}

private theorem installedAfter {c : Outbound} (ok : c.Accepted r.exit)
    (kept : r.pending.ledger.code p.env.codeAt = code) : image (c.after p r) = code := by
  rw [image,c.journal p r ok]; exact kept

private theorem assetAfter {c : Outbound} (ok : c.Accepted r.exit)
    (valid : Asset k u r.pending) (p : Process) :
    Asset k u (shut (c.after p r)).journal := by
  have post := c.journal p r ok
  apply valid.move
  · change (c.after p r).journal.ledger.code = _
    rw [post]
  · change (c.after p r).journal.ledger.state.current 30 = _
    rw [post]

private theorem feesAfter {c : Outbound} (ok : c.Accepted r.exit) (p : Process)
    (owner : Address) :
    (shut (c.after p r)).journal.ledger.state.current owner 0 =
      r.pending.ledger.state.current owner 0 := by
  change (c.after p r).journal.ledger.state.current owner 0 = _
  rw [c.journal p r ok]

private theorem postOpen (p : Process) (a : Address) (rw : p.env.readOnly = false) :
    FrameOf (opened a p) p.env := ⟨rfl,rfl,rw,rfl⟩

private theorem postClose (h : FrameOf p f) : FrameOf (shut p) f :=
  ⟨h.owner,h.codeAt,h.mutable,h.input⟩

private theorem closing (h : FrameOf p f) (c : Outbound) (r : Outcome) :
    (c.after p r).env.readOnly = false := h.mutable

private theorem shutCode (installed : image p = code) : image (shut p) = code := installed

theorem invoke (sent : Funded k s j f a n p) (word : n < EVM.modulus)
    (supports : Supported k s j f a n) :
    V1.Abort (start j f) ∨ ∃ r u, Returned k s j f a n p r u := by
  let c := hook a n (owed s n)
  let op := opened a p
  rcases c.startCall op sent.program with stop|enter
  · exact .inl (stop.prev sent.path)
  obtain ⟨r,ran,keep,frame⟩ := supports p sent enter
  have kept : r.exit.success = true → r.pending.ledger.code op.env.codeAt = code := by
    change _ → r.pending.ledger.code p.env.codeAt = code
    rw [sent.codeAt]; exact keep
  rcases c.executed op r sent.program enter ran (metered ran) kept with stop|⟨ok,path⟩
  · exact .inl (stop.prev sent.path)
  obtain ⟨slot,u,valid⟩ := frame ok
  let q := c.after op r
  have installed := installedAfter (p := op) ok (kept ok.1)
  have cpu : q.cpu = ⟨342,[],c.output 1⟩ :=
    returnedCPU (c := c) (p := op) (x := r) rfl (ok.2.2 rfl)
  have prefixPath := sent.path.trans path
  rcases V1.aborted (closeGate (a := a) (n := n) (due := owed s n)
      installed (closing (postOpen p a sent.mutable) c r) cpu) with stop|done
  · exact .inl (stop.prev prefixPath)
  obtain ⟨phase,sender,_,_,_,request⟩ := exposed a n (owed s n) p word sent.mutable
  refine .inr ⟨r,u,ran,phase,sender.trans sent.owner,request,ok,?_,?_,shutCode installed,
    prefixPath.trans done⟩
  · exact assetAfter ok valid op
  · exact (feesAfter ok op f.owner).trans slot

structure Reconciled (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (a : Address) (n : Nat) (u : DSL.State) (q : Process) : Prop where
  loan : ∃ p r y, Funded k s j f a n p ∧ Returned k s j f a n p r u ∧
    Read (received n (owed s n)) k u (recheck s a n p r) y ∧
    q = (received n (owed s n)).after (recheck s a n p r) y
  path : Path (start j f) q
  installed : image q = code
  cpu : q.cpu = ⟨382,[],(received n (owed s n)).output (u (bal 256))⟩
  owner : q.env.owner = f.owner
  writable : q.env.readOnly = false
  borrower : arg (Pure.input q.env) 4 = a.val
  asset : Asset k u q.journal
  fees : q.journal.ledger.state.current f.owner 0 = j.ledger.state.current f.owner 0

theorem reconcile (sent : Funded k s j f a n p) (done : Returned k s j f a n p r u) :
    V1.Abort (start j f) ∨ ∃ q, Reconciled k s j f a n u q := by
  let c := received n (owed s n)
  let op := recheck s a n p r
  rcases query (c := c) (p := op) done.installed done.asset rfl (wireReceived _ _ _) with stop|⟨y,read⟩
  · exact .inl (stop.prev done.path)
  have h : FrameOf op p.env :=
    postClose ((postOpen p a sent.mutable).after (hook a n (owed s n)) r)
  have endFrame := h.after c y
  refine .inr ⟨c.after op y,⟨p,r,y,sent,done,read,rfl⟩,done.path.trans read.checked.2.2,?_,?_,
    endFrame.owner.trans sent.owner,endFrame.mutable,endFrame.arg sent.argument,read.asset,?_⟩
  · exact read.checked.program done.installed
  · exact returnedCPU rfl read.amount
  · exact (congrFun (congrFun read.current f.owner) 0).trans done.unchanged

end FormalEVM.Flash.Loan
