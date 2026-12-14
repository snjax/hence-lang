import FormalEVM.Flash.ClientSite
import FormalEVM.Flash.ClientBranch
import FormalEVM.Flash.Repay
import FormalEVM.Flash.Asset

namespace FormalEVM.Flash.Client
open World World.Execution World.Calls
variable [ClientSite]
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

structure Layout (k : Token.Scope) : Prop where
  move : Token.Move.Layout k borrowerId 256
  allowance : k (.allowance borrowerId 256)
  apart : Token.Apart k (.allowance borrowerId 256)

structure Ready (k : Token.Scope) (s : DSL.State) (z : Nat) (p : Process) : Prop where
  program : image p = code
  pool : p.journal.ledger.code 256 = Flash.code
  owner : p.env.owner = borrowerSite
  writable : p.env.readOnly = false
  tally : p.journal.ledger.state.current 256 0 = z
  phase : p.journal.ledger.state.transient 256 0 = borrowerId
  asset : Loan.Asset k s p.journal

variable {k : Token.Scope} {s t : DSL.State} {z : Nat} {p q : Process}
  {c : Route} {a r : Outcome} {logs : List DSL.Effect}

theorem Ready.advance (h : Ready k s z p) (g : Nat) (b : EVM.Frame) :
    Ready k s z (next p g b p.journal) := ⟨h.program,h.pool,h.owner,h.writable,h.tally,h.phase,h.asset⟩

theorem Ready.lock (h : Ready k s z p) (c : Route) :
    phaseWord (c.ticket p).entry (c.child p) = borrowerId := by
  rw [c.entry]; exact h.phase

theorem Ready.lender (h : Ready k s z p) (c : Route) :
    (c.ticket p).entry.ledger.code (c.child p).codeAt = Flash.code := by
  rw [c.entry]; exact h.pool

omit [ClientSite] in
theorem Route.payArg (pay : c.pays = true) (fits : c.amount < EVM.modulus) (p : Process) :
    arg (Pure.input (c.child p)) 4 = c.amount := by
  have drop : (Pure.input (c.child p)).data.drop 4 = EVM.write 32 c.amount := by
    cases c <;> first | contradiction | rfl
  rw [arg,drop,EVM.read_write,Nat.mod_eq_of_lt fits]

omit [ClientSite] in
private theorem prefixRead (n x : Nat) (rest : Bytes) :
    EVM.read n (EVM.write n x ++ rest) = EVM.read n (EVM.write n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [EVM.write,List.cons_append,EVM.read,List.headD_cons,List.tail_cons,ih]

omit [ClientSite] in
theorem Route.payWire (p : Process) (pay : c.pays = true) :
    Decodes .repay (Pure.input (c.child p)) := by
  refine (repay_iff _).mpr ⟨rfl,?_,?_⟩
  · change 36 ≤ c.input.length
    simp [Route.input,EVM.slice,Route.size,pay,c.length]
  · have data : (Pure.input (c.child p)).data =
        EVM.write 4 (Flash.id .repay) ++ EVM.write 32 c.amount := by
      cases c <;> first | contradiction | rfl
    rw [data,prefixRead,EVM.read_write,Nat.mod_eq_of_lt (by decide : Flash.id .repay < 256^4)]

theorem Ready.allow (h : Ready k s z p) (pay : c.pays = true) :
    Allowed (phaseWord (c.ticket p).entry (c.child p)) (c.child p) .repay := by
  rw [h.lock]
  refine ⟨Route.payWire p pay,⟨borrowerNZ,congrArg Fin.val h.owner⟩,.inr ?_⟩
  simp [Route.child,pay,h.writable]

private theorem enable {j : State} {f : Frame} (pool : f.owner = 256) (caller : f.sender = borrowerSite)
    (asset : Loan.Asset k s j) (layout : Layout k) :
    (Repay.route f).Enabled k s (Repay.prepare j f) := by
  have word : (Repay.route f).packet.amount < EVM.modulus := EVM.read_lt 32 _
  refine ⟨by rfl,?_,asset.valid,asset.rep,word,?_⟩
  · change Token.External.Profile (j.ledger.code 30)
    rw [asset.installed]
    exact Token.External.standard
  have args := (Repay.route f).packet.amount_args word
  let a := (Repay.route f).packet
  have parsed : [Token.arg a.input 4,Token.arg a.input 36,Token.arg a.input 68] =
      [f.sender.val,256,a.amount] := args
  have u : Token.arg a.input 4 = borrowerId := (List.cons.inj parsed).1.trans (congrArg Fin.val caller)
  have v := (List.cons.inj (List.cons.inj parsed).2).1
  change Token.Move.Layout k (Token.arg a.input 4) (Token.arg a.input 36) ∧
    k (.allowance (Token.arg a.input 4) f.owner.val) ∧
    Token.Apart k (.allowance (Token.arg a.input 4) f.owner.val)
  rw [u,v,pool]
  exact ⟨layout.move,layout.allowance,layout.apart⟩

theorem Ready.enable (h : Ready k s z p) (layout : Layout k) (c : Route) :
    (Repay.route (c.child p)).Enabled k s (Repay.prepare (c.ticket p).entry (c.child p)) := by
  apply Client.enable rfl h.owner _ layout
  rw [c.entry]
  exact h.asset.move rfl rfl

theorem Ready.returned (h : Ready k s z p)
    (done : Repay.Receipt k s (c.ticket p).entry (c.child p) r a t logs) :
    Ready k t z (resume (c.ticket p) r) := by
  have yes : r.exit.success = true := by rw [done.exit]; rfl
  have journal := c.passed p r yes
  have kept : (resume (c.ticket p) r).journal.ledger.code = p.journal.ledger.code := by
    rw [journal]; change r.pending.ledger.code = _
    rw [done.installed,c.entry]; rfl
  refine ⟨?_,by rw [kept]; exact h.pool,h.owner,h.writable,?_,?_,?_⟩
  · rw [image,kept]; exact h.program
  · rw [journal]
    change r.pending.ledger.state.current 256 0 = z
    rw [(done.unchanged 256 (by decide)).1,c.entry]
    exact h.tally
  · rw [journal]
    change r.pending.ledger.state.transient 256 0 = borrowerId
    rw [done.transient,c.entry]
    exact h.phase
  · refine ⟨by rw [kept]; exact h.asset.installed,.call h.asset.valid done.child,?_,h.asset.tracked⟩
    rw [journal]
    exact done.represented

end FormalEVM.Flash.Client
