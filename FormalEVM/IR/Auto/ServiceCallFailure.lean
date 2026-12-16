import FormalEVM.IR.Auto.ServicePeerPayment
import FormalEVM.IR.Auto.ServiceCallWordResult
import FormalEVM.IR.Auto.ServiceTransferFailure
import FormalEVM.IR.Auto.ServiceReserveFailure

/-! Any checked GAS CALL returning a word may refuse locally or produce a
    failed child. The failed subtree belongs to the observed history even
    though no journal update or event can survive parent rollback. -/
namespace FormalEVM.IR.Auto.CallWord
open World World.Execution
set_option maxRecDepth 15000

inductive Refusal (q : Process) (dst : Address) (value : Nat) (data : EVM.Bytes)
    (stack : List Nat) : Exit → Process → Bool → Prop where
  | denied (stop : PeerCall.denied q value) :
      Refusal q dst value data stack .refused (PeerCall.declined q dst value stack) false
  | child {a : Outcome} (admitted : ¬ PeerCall.denied q value)
      (ran : run (PeerCall.entry q dst value) (PeerCall.child q dst value data) = some a)
      (bad : PeerCall.result a.exit = none) :
      Refusal q dst value data stack a.exit (PeerCall.finish q dst value data stack a) true

def Observed (q : Process) (dst : Address) (value : Nat) (data : EVM.Bytes)
    (ex : Exit) (fin : Process) (launched : Bool) : Prop :=
  if launched then
    ∃ a, run (PeerCall.entry q dst value) (PeerCall.child q dst value data) = some a ∧
      a.exit = ex ∧ Gate.Covered q.env.owner (PeerCall.entry q dst value)
        (PeerCall.child q dst value data) a ∧
      fin.observations = q.observations ++
        (⟨.call value,PeerCall.child q dst value data,ex,a.gasLeft⟩ :: a.observed)
  else ex = .refused ∧ fin.observations = q.observations

variable {q fin : Process} {dst : Address} {value reject : Nat} {data : EVM.Bytes}
  {stack : List Nat} {ex : Exit} {launched : Bool} {code : EVM.Bytes}

/-- No successful continuation can be observed after a refused payment. -/
theorem Refusal.checked (gate : Gate.Installed code reject) (opened : ServicePaymentResult.Open code q)
    (access : PeerCall.fee q dst value ≤ q.env.gas)
    (refused : Refusal q dst value data stack ex fin launched) (j : State) (k : StaticWord.Continuation) :
    invoke j q dst value data stack k = Gate.rejected j fin 32 ∧ PeerCall.result ex = none ∧
    Observed q dst value data ex fin launched := by
  have valid : ¬ PeerCall.invalid q dst value :=
    fun h => h.elim (Nat.not_lt.mpr access) fun e => Bool.false_ne_true (opened.rw.symm.trans e.1)
  rw [invoke,ite_eq_right valid]
  cases refused with
  | denied stop =>
    rw [ite_eq_left stop]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | child admitted ran bad =>
    have held : Gate.Installed (q.journal.ledger.code q.env.owner) reject := by
      rw [←opened.direct]; change Gate.Installed (image q) reject; rwa [opened.img]
    have covered := (blocked held opened.busy ran).1
    rw [ite_eq_right admitted,ran]
    simp only [Option.bind,StaticWord.settle,bad]
    exact ⟨rfl,True.intro,_,ran,rfl,covered,rfl⟩

end FormalEVM.IR.Auto.CallWord

namespace FormalEVM.IR.Auto.ServiceCharge
open World World.Execution
set_option maxRecDepth 16000
variable {p b : Process} {code : EVM.Bytes} {reject collect perform gas ret sold : Nat}
  {token : Address} {tail : List Nat}

/-- Resume from a funded and accepted token response, independently of
    whether a later payment or the enclosing transaction succeeds. -/
theorem Returned.resume (shared : ServicePayout.Shared code reject perform gas)
    (opened : ServicePaymentResult.Open code p) (fit : sold < 2^256)
    (access : Transfer.fee (ready p perform gas ret sold token tail) token ≤
      (ready p perform gas ret sold token tail).env.gas)
    (depth : (ready p perform gas ret sold token tail).journal.depth + 1 ≤ 1024)
    (done : Returned (ready p perform gas ret sold token tail) token (request p sold)
      ret tail b) (j : State) (k : Continuation) :
    outcome j p perform gas ret sold token tail k = k b ∧
    ServicePaymentResult.Open code b ∧ b.env = {p.env with gas := b.env.gas} ∧
    b.cpu.pc = ret ∧ b.cpu.stack = tail ∧
    ServicePaymentResult.Payments p.env.owner p.observations [.abi (.returned 1)]
      [.call (Market.Request.write token (request p sold)) (.abi (.returned 1))]
      b.observations b.journal.ledger.state.logs := by
  let pre := packed p perform ret sold tail
  let q := ready p perform gas ret sold token tail
  have hist := (ServicePaymentResult.transferred (p:=pre) (r:=request p sold)
    shared ⟨opened.img,opened.direct,opened.busy,opened.rw⟩ fit (.nil _) done).1
  obtain ⟨a,ran,ok,paid,rfl⟩ := done
  have locked := (shared.transferLocked (p:=q) opened.img opened.direct opened.busy ran (ret::tail)).2
  refine ⟨?_,⟨(Transfer.image_eq ran (ret::tail)).trans opened.img,opened.direct,locked.held opened.busy,opened.rw⟩,
    rfl,rfl,rfl,hist⟩
  rw [funded access,ite_eq_right (Nat.not_lt.mpr depth),ran]
  simp only [Option.bind,decide_eq_true_eq,ite_eq_left ok,ite_eq_right (Nat.not_lt.mpr paid)]

end FormalEVM.IR.Auto.ServiceCharge

namespace FormalEVM.IR.Auto.ServicePeerPayment
open World World.Execution
open Market.Peer (Mode)
set_option maxRecDepth 16000

variable {code : EVM.Bytes} {reject paid : Nat} {left right : Site} {p : Process}
  {dst to : Address} {value : Nat}

/-- Recover the actual site from the return PC saved by the caller. -/
def fromReturn (p : Process) : Site := ⟨p.cpu.pc,p.cpu.pc+35⟩

def Refusals (j : State) (f : World.Frame) (p : Process) (how : Mode) (value : Nat) (dst to : Address)
    (post : Exit → Prop) : Prop :=
  let q := ready p (fromReturn p) how value dst to
  let data := how.data (Pure.input p.env) to
  let stack := how.stack value dst to []
  PeerCall.fee q dst value ≤ q.env.gas →
    Market.Request.Binds q (how.request p value dst to) (PeerCall.child q dst value data) ∧
    ∀ ex fin launched, CallWord.Refusal q dst value data stack ex fin launched →
      CallWord.Observed q dst value data ex fin launched ∧
      (∃ o, run j f = some o ∧ Gate.rejected j fin 32 = some o ∧ o.pending = j ∧
        o.exit.success = false ∧ o.observed = fin.observations) ∧ post ex

theorem Certificate.locate (h : Certificate code reject paid left right)
    (how : Mode) (here : p.cpu.pc = (site left right how).collected) :
    fromReturn p = site left right how := by
  have ok := h.checked how
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold fromReturn
  rw [here,←ok.1.1.2.2.1]

theorem Certificate.refusals (h : Certificate code reject paid left right)
    (how : Mode) (opened : ServicePaymentResult.Open code p)
    (here : p.cpu.pc = (site left right how).collected)
    (stack : p.cpu.stack = how.stack value dst to []) (j : State)
    {f : World.Frame} (parent : run j f = World.Execution.eval j p)
    (post : Exit → Prop) (stop : ∀ ex, PeerCall.result ex = none → post ex) :
    Refusals j f p how value dst to post := by
  unfold Refusals
  rw [h.locate how here]
  intro q data xs access
  refine ⟨request p _ _ _ _ _,?_⟩
  intro ex fin launched refused
  obtain ⟨result,bad,obs⟩ := refused.checked h.gate (opened.next _ _) access j
    (continuation j paid how value dst to)
  have paid : ¬ p.env.gas < how.cost (Pure.input p.env) p.cpu.memory := by
    have lo : 2 ≤ p.env.gas - how.cost (Pure.input p.env) p.cpu.memory :=
      Nat.le_trans (Nat.le_add_right 2 _) access
    omega
  refine ⟨obs,?_,stop ex bad⟩
  have failed : run j f = Gate.rejected j fin 32 := by
    rw [parent,h.eval how opened.img here stack j,outcome,ite_eq_right paid]
    exact result
  rw [failed]
  unfold Gate.rejected
  split <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

end FormalEVM.IR.Auto.ServicePeerPayment
