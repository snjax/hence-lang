import Hence.IR.Auto.ServiceInteractionProbe
import Hence.IR.Auto.ServiceChildRejection
import Hence.IR.Auto.FrameAbort
import Hence.Market.FrameGas

/-! A rejected call forces rollback. The executable premise starts at
    byte zero with an ordinary frame and consumes no parent receipt.
    Apply inversion to both guarded entries and snapshot reads. -/
namespace Hence.Market.Replay
open World World.Execution IR IR.Auto DSL.Exchange.Full ServiceInteractionProbe
attribute [local irreducible] run project
set_option maxHeartbeats 500000

variable {actions : List Nat} {boot body : EVM.Bytes} {base total : Nat} {w : Witness}
  {p : DSL.Service.Program} {live : LP.Scope} {j : State} {f : Frame}
  {s t : DSL.State} {o : Outcome}

abbrev readSignatures := ServiceReadResult.signatures imports

/-- Obtain the search policy from the verified dispatcher. -/
def rejectedCall (w : Witness) (fuel : Nat) (j : State) (f : Frame) :=
  probe readSignatures (decide (w.protection f = .snapshot)) fuel j f

private theorem SwapResult.clear (h : SwapResult actions p j f s o) :
    Clear readSignatures f.owner o.observed := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,reads,ack,paid,_⟩ := h
  exact receipts reads ack paid

private theorem LPReceipt.clear {pool req n model words name args shares}
    (h : LPReceipt actions pool o t req n model words name args shares)
    (ack : ServiceReadResult.acknowledged readSignatures (.call req (.abi (.returned n))) = true) :
    Clear readSignatures pool o.observed := by
  obtain ⟨_,_,_,_,_,read,paid,_⟩ := h
  exact receipts read (Bool.and_eq_true_iff.mpr ⟨ack,rfl⟩) paid

private theorem LPAccounting.clear {words kind}
    (h : LPAccounting actions w j f s o t words kind) :
    Clear readSignatures f.owner o.observed := by
  cases kind
  · exact h.2.2.2.clear rfl
  · obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := h
    exact bill.clear rfl
  · obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := h
    exact bill.clear rfl

theorem Applied.interactions (h : Applied actions w p live j f s o t)
    (gated : w.protection f = .gated) : Clear readSignatures f.owner o.observed := by
  rcases h with ⟨_,_,swap⟩ | ⟨r,_,_,mode,post⟩
  · exact swap.2.2.clear
  cases r with
  | getter _ | update _ =>
    first | obtain ⟨_,_,_,_,_,empty⟩ := post.2.1 | obtain ⟨_,_,_,_,_,empty⟩ := post.1
    simp [Clear, empty]
  | quote _ => rw [mode,Role.protection] at gated; contradiction
  | direct _ | routed _ => exact post.2.2.clear
  | liquidity _ =>
    obtain ⟨_,_,_,lp⟩ := post
    exact lp.accounting.clear

/-- Snapshot children can re-enter and catch a failure inside the same
    contract. At a snapshot entry only the first direct call is justified
    by the one-read postcondition. Its receipt precedes every descendant. -/
theorem Applied.accepted {v : Observation} (h : Applied actions w p live j f s o t)
    (seen : v ∈ o.observed) (head : w.protection f = .snapshot → o.observed.head? = some v) :
    failed readSignatures f.owner v = false := by
  cases mode : w.protection f with
  | gated => exact h.interactions mode v seen
  | snapshot =>
    have first := head mode
    rcases h with ⟨_,gated,_⟩ | ⟨r,_,_,role,post⟩
    · rw [gated] at mode; contradiction
    cases r <;> try (rw [role,Role.protection] at mode; contradiction)
    obtain ⟨token,n,_,_,read,_⟩ := post.2.1
    obtain ⟨_,_,_,_,matched,history,_⟩ := read.receipt
    rw [history] at first
    cases Option.some.inj first
    have ack := ServiceReadResult.accepted (types := readSignatures)
      (req := Market.Request.read token f.owner) (ans := .abi (.returned n)) rfl matched
    simp [failed,ack]

/-- The full journal is restored even if the remaining gas cannot pay for
    the rejection. With a sufficient frame budget and a permitted call mode,
    the only possibility is the exact source-level empty revert. -/
def RefusalResult (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) (j : State) (f : Frame) (s : DSL.State) (o : Outcome) : Prop :=
  Rollback.Restored j f.gas o ∧
  ((o.exit = .reverted [] ∧ ServiceReplay.SourceRevert p j f s o [] (w.protection f)) ∨
   (o.exit = .exception ∧ o.gasLeft = 0 ∧
     ((f.readOnly = true ∧ w.viewFrame f = false) ∨ f.gas < w.callBudget actions body f)))

private theorem Checked.failureResult (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) (sep : LP.Separate live)
    (img : ServiceReplay.Installed body j f) (fit : Inputs live j f)
    (st : StateAt p live (project j f.owner) s) (free : ¬ Gate.locked j f.owner)
    (allowed : ¬ ServiceReplay.denied p (Pure.input f)) (ran : run j f = some o)
    (failedExit : o.exit.success = false) : RefusalResult w actions body p j f s o := by
  have restored := (h.safety.rollback img.image ran).1 failedExit
  refine ⟨restored,?_⟩
  rcases restored.reason with rev | ⟨exc,spent,_⟩
  · left
    have rejection := h.classifiedRule src sep img fit st ran rev
    rcases rejection with ⟨busy,_⟩ | ⟨_,source⟩
    · exact (free busy).elim
    exact ⟨rev.trans (congrArg Exit.reverted source.1), source.1 ▸ source⟩
  · refine .inr ⟨exc,spent,?_⟩
    by_cases permitted : f.readOnly = false ∨ w.viewFrame f = true
    · right
      apply Nat.lt_of_not_le
      intro enough
      have funded := h.callFunded src img fit sep st free allowed permitted enough ran
      rw [exc] at funded
      simp at funded
    left
    simpa using permitted

def Witness.interactionFailures (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) : Prop :=
  ∀ {live j f s v}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s → ¬ Gate.locked j f.owner →
    ¬ ServiceReplay.denied p (Pure.input f) →
    Rejected readSignatures (decide (w.protection f = .snapshot)) j f v →
    ∃ o, run j f = some o ∧ v ∈ o.observed ∧ failed readSignatures f.owner v = true ∧
      (w.protection f = .snapshot → o.observed.head? = some v) ∧
      RefusalResult w actions body p j f s o

theorem Checked.interactionFailures (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) : w.interactionFailures actions body p := by
  intro live j f s v sep img fit st free allowed found
  obtain ⟨o,ran,seen,bad,head⟩ := found.sound h.opcodes img.image img.native
  have failedExit : o.exit.success = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨_,app,_⟩ := h.stateStep src sep img fit st ran ok free allowed
    rw [app.accepted seen (fun eq => head (decide_eq_true eq))] at bad
    contradiction
  exact ⟨o,ran,seen,bad,fun eq => head (decide_eq_true eq),
    h.failureResult src sep img fit st free allowed ran failedExit⟩

theorem Checked.coveredCalls (h : Checked actions boot body base total w)
    (scan : ServiceLocalRefusal.checks body w.reject = true) :
    Gate.Installed body w.reject ∧ ServiceLocalRefusal.Covers body w.reject := by
  have gate := GatedBucket.installed h.views.decoding.admission.router.checked
  exact ⟨gate,ServiceLocalRefusal.covers scan gate⟩

/-- Refusal by the caller's EVM before creating a child frame. -/
def localRefusal (w : Witness) := ServiceLocalRefusal.probe w.reject

def Witness.localRefusals (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) : Prop :=
  ServiceLocalRefusal.Covers body w.reject ∧
  ∀ {live j f s pc cost}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s → ¬ Gate.locked j f.owner →
    ¬ ServiceReplay.denied p (Pure.input f) →
    ServiceLocalRefusal.Refused j f w.reject pc cost →
    ∃ o, run j f = some o ∧ RefusalResult w actions body p j f s o ∧
      ∃ before after m, Coverage.Reached (start j f) before ∧ before.cpu.pc = pc ∧
        Calls.parse ((image before)[pc]?.getD 0) before.cpu.stack = .call m ∧
        (before.journal.depth + 1 > 1024 ∨ before.journal.ledger.balance before.env.owner < m.transfer) ∧
        step before = .next after ∧ Gate.rejected j after cost = some o ∧ o.observed = before.observations

theorem Checked.localRefusals (h : Checked actions boot body base total w)
    (scan : ServiceLocalRefusal.checks body w.reject = true)
    (src : DSL.Service.Translation actions imports p) : w.localRefusals actions body p := by
  refine ⟨(h.coveredCalls scan).2,?_⟩
  intro live j f s pc cost sep img fit st free allowed found
  obtain ⟨o,ran,failedExit,before,after,path,rfl,declined,move,rejected,history⟩ :=
    found.sound (GatedBucket.installed h.views.decoding.admission.router.checked) img.image img.native
  obtain ⟨msg,parsed,why⟩ := ServiceLocalRefusal.cause declined
  exact ⟨o,ran,h.failureResult src sep img fit st free allowed ran failedExit,
    before,after,msg,path,rfl,parsed,why,move,rejected,history⟩

/-- Return the call PC, rejection cost and direct receipt. -/
def childRejection (w : Witness) := ServiceLocalRefusal.childProbe w.reject

/-- A reached direct call and its child result suffice to check the actual
    continuation. In particular, Handler.failed certifies every zero status. -/
def Witness.childRejections (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) : Prop :=
  (∀ {live j f s before ticket child}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s → ¬ Gate.locked j f.owner →
    ¬ ServiceReplay.denied p (Pure.input f) →
    Coverage.Reached (start j f) before → step before = .enter ticket →
    run ticket.entry ticket.child = some child →
    ∃ kind, ServiceLocalRefusal.handler body w.reject before.cpu.pc = some kind ∧
      (kind.rejects (resume ticket child) child.exit = true →
        ∃ o, ServiceLocalRefusal.RejectedChild j f before ticket child kind o ∧
          RefusalResult w actions body p j f s o)) ∧
  ∀ {live j f s fuel pc cost v}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s → ¬ Gate.locked j f.owner →
    ¬ ServiceReplay.denied p (Pure.input f) →
    childRejection w fuel j f = some (pc,cost,v) →
    ∃ before ticket child kind o, Coverage.Reached (start j f) before ∧ before.cpu.pc = pc ∧
      step before = .enter ticket ∧ run ticket.entry ticket.child = some child ∧
      ServiceLocalRefusal.handler body w.reject pc = some kind ∧
      kind.rejects (resume ticket child) child.exit = true ∧
      kind.cost (resume ticket child) = cost ∧ v = ⟨ticket.msg.kind,ticket.child,child.exit,child.gasLeft⟩ ∧
      ServiceLocalRefusal.RejectedChild j f before ticket child kind o ∧
      RefusalResult w actions body p j f s o

theorem Checked.childRejections (h : Checked actions boot body base total w)
    (scan : ServiceLocalRefusal.checks body w.reject = true)
    (src : DSL.Service.Translation actions imports p) : w.childRejections actions body p := by
  obtain ⟨gate,all⟩ := h.coveredCalls scan
  constructor
  · intro live j f s before ticket child sep img fit st free allowed path move ran
    obtain ⟨kind,found,settled⟩ := all.returned gate img.image img.native path move ran
    refine ⟨kind,found,?_⟩
    intro bad
    obtain ⟨o,result⟩ := settled bad
    exact ⟨o,result,h.failureResult src sep img fit st free allowed result.1 result.2.1⟩
  · intro live j f s fuel pc cost v sep img fit st free allowed found
    obtain ⟨before,ticket,child,kind,o,path,atPC,move,ran,seen,bad,fee,receipt,result⟩ :=
      all.childProbe_sound gate img.image img.native found
    exact ⟨before,ticket,child,kind,o,path,atPC,move,ran,seen,bad,fee,receipt,result,
      h.failureResult src sep img fit st free allowed result.1 result.2.1⟩

/-- Exceptions before a call starts consume the entire parent gas
    budget. No direct or nested observations are appended by that call. -/
def Witness.callAborts (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) : Prop :=
  ∀ {live j f s pc why}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s → ¬ Gate.locked j f.owner →
    ¬ ServiceReplay.denied p (Pure.input f) →
    ((∃ fuel, CallAbort.probe fuel j f = some (pc,why)) ∨ CallAbort.At j f pc why) →
    ∃ before, Coverage.Reached (start j f) before ∧ before.cpu.pc = pc ∧
      CallAbort.reason before = some why ∧ step before = .halt .exception 0 ∧
      run j f = some ⟨j,.exception,0,before.observations⟩ ∧
      ((f.readOnly = true ∧ w.viewFrame f = false) ∨ f.gas < w.callBudget actions body f)

theorem Checked.callAborts (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) : w.callAborts actions body p := by
  intro live j f s pc why sep img fit st free allowed found
  have located : CallAbort.At j f pc why := by
    rcases found with ⟨fuel,hit⟩ | hit
    · exact CallAbort.probe_sound hit
    exact hit
  obtain ⟨before,path,atPC,bad,stop,ran⟩ := located.sound img.native
  refine ⟨before,path,atPC,bad,stop,ran,?_⟩
  rcases (h.failureResult src sep img fit st free allowed ran rfl).2 with ⟨rev,_⟩ | ⟨_,_,why⟩
  · contradiction
  exact why

/-- Includes locked frames and denied inputs. The gas threshold is local
    to the exact reached instruction. A frame's remaining budget can be
    too small even when its entry had enough gas to clear earlier checks. -/
def Witness.frameAborts (w : Witness) (actions : List Nat) (body : EVM.Bytes)
    (p : DSL.Service.Program) : Prop :=
  ∀ {live j f s}, LP.Separate live → ServiceReplay.Installed body j f →
    Inputs live j f → StateAt p live (project j f.owner) s →
    (∀ {o}, run j f = some o → o.exit = .exception →
      ∃ before, FrameAbort.probe (f.gas+1) j f = some before) ∧
    (∀ {before}, Coverage.Reached (start j f) before → ∀ gas left,
      step {before with env := {before.env with gas}} = .halt .exception left ↔
        (FrameAbort.demand before).fails gas = true ∧ left = 0) ∧
    ∀ {before}, ((∃ fuel, FrameAbort.probe fuel j f = some before) ∨
      (Coverage.Reached (start j f) before ∧ (FrameAbort.demand before).fails before.env.gas = true)) →
      Coverage.Reached (start j f) before ∧ (FrameAbort.demand before).fails before.env.gas = true ∧
      run j f = some ⟨j,.exception,0,before.observations⟩ ∧ ¬ w.funded actions body p j f

theorem Checked.frameAborts (h : Checked actions boot body base total w)
    (src : DSL.Service.Translation actions imports p) : w.frameAborts actions body p := by
  intro live j f s sep img fit st
  refine ⟨fun {_} => FrameAbort.complete, fun {_} _ => FrameAbort.precise _, ?_⟩
  intro before found
  obtain ⟨path,bad⟩ := found.elim (fun ⟨_,hit⟩ => FrameAbort.probe_sound hit) id
  have ran := FrameAbort.rollback img.native path bad
  refine ⟨path,bad,ran,?_⟩
  intro paid
  rcases h.fundedFrame src sep img fit st paid ran with rev | ⟨_,ret⟩ <;> contradiction

end Hence.Market.Replay
