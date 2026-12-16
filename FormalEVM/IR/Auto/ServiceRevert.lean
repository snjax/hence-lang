import FormalEVM.IR.Auto.ServiceCallFailure
import FormalEVM.IR.Auto.ServicePaymentReplay
import FormalEVM.IR.Auto.ServicePeerCompletion

/-! Recover the first failed request from a recorded REVERT. This is the
    converse of replaying a refusal witness. An exception or an absent child
    cannot serve as a completed REVERT. Successful prefixes consume gas
    and yield the state from which the next request is issued. -/
namespace FormalEVM.IR.Auto
open World World.Execution
set_option maxRecDepth 16000

namespace Revert
variable {j : State} {o : Outcome} {bs : EVM.Bytes} {obs : List Observation}
  {p : Process} {n : Nat} {k : Option Outcome}

theorem low {test : Prop} [Decidable test]
    (eq : (if test then some (⟨j,.exception,0,obs⟩ : Outcome) else k) = some o)
    (stop : o.exit = .reverted bs) : ¬test ∧ k = some o := by
  split at eq
  · cases eq; contradiction
  exact ⟨by assumption,eq⟩

theorem final {s : State} {data : EVM.Bytes}
    (eq : Gate.finalResult j p n s (.returned data) = some o)
    (stop : o.exit = .reverted bs) : False := by
  unfold Gate.finalResult at eq
  split at eq <;> cases eq <;> contradiction

theorem rejected (eq : Gate.rejected j p n = some o) (stop : o.exit = .reverted bs) :
    bs = [] ∧ o.pending = j ∧ o.observed = p.observations ∧
    n ≤ p.env.gas ∧ o.gasLeft = p.env.gas - n := by
  unfold Gate.rejected at eq
  obtain ⟨fuel,eq⟩ := low eq stop
  cases eq
  cases stop
  exact ⟨rfl,rfl,rfl,Nat.le_of_not_lt fuel,rfl⟩

/-- Consume gas guards and real child runs. Stop at the first branch that
    could itself return a REVERT instead of jumping to the continuation. -/
macro "follow_revert " step:ident " with " stop:ident : tactic =>
  `(tactic|
    (repeat' first
      | (payment_op $step is Market.Exact.low; unfold Market.Exact.low at $step:ident)
      | (payment_op $step is Gate.finalResult; exact (Revert.final $step $stop).elim)
      | (payment_op $step is Option.bind
         obtain ⟨_,_,$step:ident⟩ := Option.bind_eq_some_iff.mp $step)
      | (payment_op $step is ite
         obtain ⟨_,$step:ident⟩ := Revert.low $step $stop)))

end Revert

variable {j : State} {o : Outcome} {bs : EVM.Bytes} {p : Process} {token : Address}
  {ret gas sold perform value : Nat} {tail : List Nat} {req : Transfer.Request}
  {k : Process → Option Outcome}

/-- Filter the current frame and emit the successful continuation if any.
    The same inversion is usable with transfer and transferFrom. -/
theorem ServicePayout.reverted
    (eq : invokeThen j p gas token req ret tail k = some o)
    (stop : o.exit = .reverted bs) :
    let q := ready p gas token req (ret::tail)
    Transfer.fee q token ≤ q.env.gas ∧
      ((∃ ex fin launched, ServiceCharge.Refusal q token req (ret::tail) ex fin launched ∧
        Gate.rejected j fin 46 = some o) ∨
       (q.journal.depth + 1 ≤ 1024 ∧ ∃ b, ServiceCharge.Returned q token req ret tail b ∧ k b = some o)) := by
  unfold invokeThen at eq
  dsimp only at eq
  follow_revert eq with stop
  rename_i _ paid
  refine ⟨Nat.le_of_not_lt paid,?_⟩
  split at eq
  next deep => exact .inl ⟨_,_,_,.depth deep,eq⟩
  next depth =>
    follow_revert eq with stop
    rename_i a ran
    split at eq
    next ack =>
      follow_revert eq with stop
      rename_i fuel
      exact .inr ⟨Nat.le_of_not_lt depth,_,⟨a,ran,of_decide_eq_true ack,Nat.le_of_not_lt fuel,rfl⟩,eq⟩
    next bad => exact .inl ⟨_,_,_,.child (Nat.le_of_not_lt depth) ran (fun ok => bad (decide_eq_true ok)),eq⟩

def ServiceCharge.Reversion (q : Process) (token : Address) (req : Transfer.Request)
    (ret : Nat) (tail : List Nat) (k : Continuation) (o : Outcome) : Prop :=
  Transfer.fee q token ≤ q.env.gas ∧
    ((∃ ex fin launched, Refusal q token req (ret::tail) ex fin launched) ∨
     (q.journal.depth + 1 ≤ 1024 ∧ ∃ b, Returned q token req ret tail b ∧ k b = some o))

theorem ServiceCharge.reverted
    (eq : outcome j p perform gas ret sold token tail k = some o)
    (stop : o.exit = .reverted bs) :
    let q := ready p perform gas ret sold token tail
    Reversion q token (request p sold) ret tail k o := by
  unfold outcome at eq
  obtain ⟨paid,failed | next⟩ := ServicePayout.reverted (Revert.low eq stop).2 stop
  · obtain ⟨_,_,_,refused,_⟩ := failed
    exact ⟨paid,.inl ⟨_,_,_,refused⟩⟩
  exact ⟨paid,.inr next⟩

theorem CallWord.reverted {data : EVM.Bytes} {next : StaticWord.Continuation}
    (eq : invoke j p token value data tail next = some o) (stop : o.exit = .reverted bs)
    (finish : ∀ q x, next q x = some o → False) :
    PeerCall.fee p token value ≤ p.env.gas ∧
    ∃ ex fin launched, Refusal p token value data tail ex fin launched := by
  unfold invoke at eq
  follow_revert eq with stop
  rename_i valid
  refine ⟨Nat.le_of_not_lt fun h => valid (.inl h),?_⟩
  split at eq
  next denied => exact ⟨_,_,_,.denied denied⟩
  next admitted =>
    follow_revert eq with stop
    rename_i a ran
    unfold StaticWord.settle at eq
    split at eq
    next bad => exact ⟨_,_,_,.child admitted ran bad⟩
    next =>
      follow_revert eq with stop
      exact (finish _ _ eq).elim


namespace ServicePeerPayment
open Market.Peer (Mode)

def Reverts (j : State) (f : World.Frame) (p : Process) (how : Mode) (value : Nat)
    (dst to : Address) : Prop :=
  let q := ready p (fromReturn p) how value dst to
  let data := how.data (Pure.input p.env) to
  let stack := how.stack value dst to []
  ∀ o bs, run j f = some o → o.exit = .reverted bs →
    PeerCall.fee q dst value ≤ q.env.gas ∧
    ∃ ex fin launched, CallWord.Refusal q dst value data stack ex fin launched

theorem Certificate.reverts {code raw deps reject left right paid tokenPaid done reply dst to f}
    (h : Certificate code reject paid left right)
    (completion : ServiceCompletion.Certificate raw deps code tokenPaid paid done reply)
    (how : Mode) (opened : ServicePaymentResult.Open code p)
    (here : p.cpu.pc = (site left right how).collected)
    (stack : p.cpu.stack = how.stack value dst to []) (j : State)
    (parent : run j f = World.Execution.eval j p) :
    Reverts j f p how value dst to := by
  unfold Reverts
  rw [h.locate how here]
  intro q data xs o bs ran stop
  have eq := (parent.trans (h.complete completion how opened.img here stack opened.rw j)).symm.trans ran
  simp only [ServicePeerCompletion.outcome] at eq
  follow_revert eq with stop
  refine CallWord.reverted eq stop ?_
  intro q x h
  unfold ServicePeerCompletion.receipt at h
  exact Revert.final h stop

end ServicePeerPayment
end FormalEVM.IR.Auto
