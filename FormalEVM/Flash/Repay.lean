import FormalEVM.Flash.Collect
import FormalEVM.V1.Children
import FormalEVM.Proof.MemOps
import FormalEVM.DSL.Pure

namespace FormalEVM.Flash.Repay
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

section
open DSL DSL.Examples

def request (z : DSL.State) (caller n : Nat) : Context :=
  {read := z,sender := caller,args := [n]}

def plan (caller n : Nat) : Plan :=
  {result := .success 1,
   trace := [.call 30 ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩
     [caller,256,n] (.certified "Token") .closed (.returned 1)]}

private theorem pull_def (h) : TokenABI.select "transferFrom" .bool h =
    ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩ := rfl

private def method := (DSL.Examples.Flash.method "repay").getD DSL.Examples.Flash.initializer

theorem specification {caller n : Nat} (valid : caller < 2^160) (fits : n < 2^256)
    (z : DSL.State) (o : DSL.Outcome) (t : DSL.State) :
    DSL.Examples.Flash.admits "repay" (request z caller n) [.returned 1] o t ↔
      o = (plan caller n).toOutcome ∧ t = z := by
  have exec : method.execute (request z caller n) [.returned 1] = some (plan caller n) := by
    simp [method,Contract.method,DSL.Examples.Flash,request,DSL.Method.execute,Signature.accepts,
      Ty.fits,fits,List.foldlM,DSL.Frame.step,DSL.Frame.apply,enabled,Expr.eval,
      DSL.Frame.interact,wireArgs,Expr.output,valid,DSL.Frame.close,DSL.Method.outputValue,
      underfunded,plan,pull_def]
  have inv := Contract.stateless_invariant (contract := DSL.Examples.Flash) rfl rfl
  have checked : DSL.Examples.Flash.valid = true := by decide +kernel
  have ok : Ty.address.fits (request z caller n).sender = true := by simp [Ty.fits,request,valid]
  unfold Contract.admits
  rw [show DSL.Examples.Flash.method "repay" = some method from rfl]
  simp [exec,ok,checked,inv]
  simp [Plan.realizes,plan,Equations.nil_iff,inv,request]
end

variable {j : State} {f : Frame} {k : Token.Scope} {s : DSL.State}
  {p : Process} {a : Outcome}

def restored (p : Process) :=
  next p 4 ⟨160,[0,p.env.sender.val],p.cpu.memory⟩ p.journal

def unlocked (p : Process) :=
  next (restored p) 100 ⟨161,[],p.cpu.memory⟩
    (writeTransient p.journal p.env.owner 0 p.env.sender.val)

def done (p : Process) :=
  next (unlocked p) 5 ⟨164,[0,32],p.cpu.memory⟩ (unlocked p).journal

theorem restore (installed : image p = code) (rw : p.env.readOnly = false)
    (cpu : p.cpu = ⟨158,[],p.cpu.memory⟩) :
    Straight p 109 (done p) := by
  have start : Straight p 4 (restored p) := Straight.unchanged (by
    rw [installed,cpu]
    exact Block.repayRestore _ _ _ _)
  have op : opcode (restored p) = 0x5d := by
    rw [opcode,show image (restored p) = code from installed]; rfl
  have lock : Straight (restored p) 100 (unlocked p) :=
    .single (step_tstore (k := 0) (v := p.env.sender.val) (stack := []) op rfl rw)
      (by decide) (by simp)
  have finish : Straight (unlocked p) 5 (done p) := Straight.unchanged (by
    rw [show image (unlocked p) = code from installed]
    exact Block.repayDone _ _ _ _)
  exact (start.trans lock).trans finish

theorem returned {tail : Bytes} (installed : image p = code)
    (memory : p.cpu.memory = EVM.write 32 1 ++ tail) :
    step (done p) = .halt (.returned (EVM.write 32 1)) (done p).env.gas := by
  have fits : 0 + 32 ≤ p.cpu.memory.length := by simp [memory]
  have slice : EVM.slice p.cpu.memory 0 32 = EVM.write 32 1 := by
    rw [EVM.sliceTaken fits,memory,List.drop_zero]; rfl
  exact halt_pure (revert := false) (cost := 0) (by
    rw [show image (done p) = code from installed]
    change EVM.Action.halt (EVM.expand p.cpu.memory 0 32) false (EVM.slice p.cpu.memory 0 32) = _
    rw [EVM.paidMemory fits,slice]) (Nat.zero_le _)

/-- Exposes both DSL transitions and the exact observation of the real
    token subcall. The journal is restored outside the token, including
    the transient phase of the calling loan, so a second repay is possible. -/
structure Receipt (k : Token.Scope) (s : DSL.State) (j : State) (f : Frame)
    (r a : Outcome) (t : DSL.State) (events : List DSL.Effect) : Prop where
  exit : r.exit = .returned (EVM.write 32 1)
  dsl : ∀ (z : DSL.State) (o : DSL.Outcome) (z' : DSL.State),
    DSL.Examples.Flash.admits "repay" (request z f.sender.val (arg (Pure.input f) 4))
      [.returned 1] o z' ↔
    o = (plan f.sender.val (arg (Pure.input f) 4)).toOutcome ∧ z' = z
  called : (route f).Result k s (prepare j f) a
  success : a.exit.success = true
  observed : r.observed = [(route f).observation (prepare j f) a]
  child : (route f).Admitted s t events
  represented : Token.Represents k (project r.pending 30) t
  logs : Token.Trace (context j ((route f).child (prepare j f))) (project j 30)
    events r.pending.ledger.state.logs
  unchanged : ∀ addr, addr ≠ 30 →
    r.pending.ledger.state.current addr = j.ledger.state.current addr ∧
    r.pending.warmSlot addr = j.warmSlot addr
  transient : r.pending.ledger.state.transient = j.ledger.state.transient
  original : r.pending.ledger.state.original = j.ledger.state.original
  balance : r.pending.ledger.balance = j.ledger.balance
  installed : r.pending.ledger.code = j.ledger.code
  depth : r.pending.depth = j.depth

private theorem receipt (ok : Allowed (phaseWord j f) f .repay)
    (pool : f.owner.val = 256) (info : (route f).Result k s (prepare j f) a)
    (yes : a.exit.success = true) :
    let q := (route f).after (prepare j f) a
    ∃ t events, Receipt k s j f
      (close j (done q) (.returned (EVM.write 32 1)) (done q).env.gas) a t events := by
  let p := prepare j f
  let q := (route f).after p a
  have mutable : f.readOnly = false := ok.2.2.resolve_left (by decide)
  obtain ⟨t,events,child,rep,logs⟩ := info.effect yes pool mutable
  have kept := info.noninterference yes
  have commit : q.journal = {a.pending with depth := j.depth} := (route f).committed p yes
  refine ⟨t,events,rfl,specification (n := arg (Pure.input f) 4) f.sender.isLt (EVM.read_lt 32 _),info,yes,
    info.observations,child,?_,?_,kept.2.2.2.2,?_,kept.2.2.1,info.balance yes,kept.1,
    kept.2.2.2.1⟩
  · intro key mem
    change q.journal.ledger.state.current 30 key.slot = _
    rw [commit]; exact rep key mem
  · change Token.Trace _ _ _ q.journal.ledger.state.logs
    rw [commit]; exact logs
  · change (writeTransient q.journal f.owner 0 f.sender.val).ledger.state.transient = _
    have prev : q.journal.ledger.state.transient =
        (writeTransient j f.owner 0 closed).ledger.state.transient := kept.2.1
    have same : f.sender.val = j.ledger.state.transient f.owner 0 := ok.2.1.2
    funext addr key
    change (if addr = f.owner ∧ key = 0 then f.sender.val
      else q.journal.ledger.state.transient addr key) = _
    rw [prev]
    split
    next h => rw [h.1,h.2,same]
    next h => simp [writeTransient,h]

/-- All gas budgets, all warm/cold configurations and depths, including
    token reverts and out-of-gas after a successful transfer. -/
theorem checked (native : precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (pool : f.owner.val = 256) (ok : Allowed (phaseWord j f) f .repay)
    (cert : (route f).Enabled k s (prepare j f)) :
    V1.Abort (start j f) ∨
    ∃ r a t events, run j f = some r ∧ Receipt k s j f r a t events := by
  rcases V1.aborted (packet installed ok) with stop|head
  · exact .inl stop
  rcases collect (p := prepare j f) (f := f) installed cert with stop|⟨a,info,yes,path⟩
  · exact .inl (stop.prev head)
  let q := (route f).after (prepare j f) a
  have imageQ : image q = code := info.image_kept.trans installed
  have rw : q.env.readOnly = false := ok.2.2.resolve_left (by decide)
  rcases V1.aborted (restore imageQ rw rfl) with stop|tail
  · exact .inl (stop.prev (head.trans path))
  have endStep := returned (tail := (route f).packet.tail) imageQ rfl
  have result := run_of_path native ((head.trans path).trans tail) (halt endStep j)
  obtain ⟨t,events,ok'⟩ := receipt ok pool info yes
  exact .inr ⟨_,a,t,events,result,ok'⟩

end FormalEVM.Flash.Repay
