import FormalEVM.Market.Liquidity.Run
import FormalEVM.Market.Purchase
import FormalEVM.Market.Route.Order

namespace FormalEVM.Market.Route
open World World.Execution
open DSL.Service (Effect Answer)
open DSL.Exchange.Full.Liquidity (Verdict Trace)
open Liquidity (Origin Seen Unsupported Observed Bound Model)
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def Purchase (pool : Address) (events : Trace) (logs : List EVM.Storage.Log) : Prop :=
  ∃ preceding caller sold eth,
    events = [.log "EthPurchase" [caller,sold,eth]] ∧
    logs = preceding ++ [ethPurchase pool.val caller sold eth]

set_option maxHeartbeats 2000000 in
theorem encoded (pool : Address) (caller sold eth : Nat) :
    ethPurchase pool.val caller sold eth =
      Liquidity.encodedLog pool "EthPurchase" caller sold eth := by
  have h : EVM.keccak "EthPurchase(address,uint256,uint256)".toUTF8.toList =
      0x7f4091b46c33e918a0f3aa42307641d17bb67029427a5369e54b353984238705 := by decide +kernel
  simp only [Liquidity.encodedLog,show ("EthPurchase" : String) ≠ "Transfer" by decide, ↓reduceIte]
  rw [←show "EthPurchase(address,uint256,uint256)" = "EthPurchase" ++ "(address,uint256,uint256)" from rfl,h]
  rfl

def Agrees (o : Origin) (r : DSL.Service.Return) (t : DSL.State) (events : Trace)
    (a : Outcome) : Prop :=
  match r with
  | .failure why => a.pending = o.entry ∧ t = o.source ∧ events = [] ∧
      ((why = .empty ∧ a.exit = .reverted []) ∨
       (why = .staticViolation ∧ a.exit = .exception ∧ a.gasLeft = 0))
  | .success ns =>
      a.exit = .returned (ns.flatMap (EVM.write 32)) ∧
      t = o.source ∧ DSL.Exchange.Valid t ∧ Exchange.Represents o.scope (project a.pending o.pool) t ∧
      a.pending.ledger.state.transient o.pool 0 = 0 ∧ Purchase o.pool events a.pending.ledger.state.logs

def Receipt (o : Origin) (before : List Observation) (tr : Trace) (model : Model)
    (a : Outcome) : Prop :=
  ∃ rs calls obs r t events,
    Seen o rs calls obs ∧ a.observed = before ++ obs ∧
    model rs = some (⟨r,tr ++ calls ++ events⟩,t) ∧ Agrees o r t events a

def Handles (o : Origin) (before : List Observation) (tr : Trace) (model : Model) :
    Option Outcome → Prop
  | none => Unsupported o
  | some a => (a.pending = o.entry ∧ a.exit = .exception ∧ a.gasLeft = 0) ∨ Receipt o before tr model a

def Checks (o : Origin) (p : Process) (tr : Trace) (model : Model) : Prop :=
  Handles o p.observations tr model (eval o.entry p)

variable {o : Origin} {tr : Trace} {p q : Process} {m n : Model} {obs : List Observation}
  {xs : List Observation} {gas : Nat} {a : Option Outcome} {c : DSL.Service.Invocation} {r : Answer}

theorem Handles.fault : Handles o obs tr m (some ⟨o.entry,.exception,0,xs⟩) :=
  Or.inl ⟨rfl,rfl,rfl⟩

theorem Handles.missing {f : Frame} {j : State} (bound : Bound o p c f) (ran : run j f = none) :
    Handles o obs tr m none := ⟨p,f,c,j,bound,ran⟩

theorem Handles.revert (stop : m [] = some (⟨.failure .empty,tr⟩,o.source)) :
    Handles o obs tr m (some ⟨o.entry,.reverted [],gas,obs⟩) :=
  Or.inr ⟨[],[],[],.failure .empty,o.source,[],.nil,by simp,by simpa using stop,
    rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem Handles.rejected (stop : m [] = some (⟨.failure .empty,tr⟩,o.source)) :
    Handles o p.observations tr m (Gate.rejected o.entry p gas) := by
  unfold Gate.rejected; split
  · exact .fault
  · exact .revert stop

theorem Handles.head (h : Observed o c r xs) (step : ∀ rs, m (r::rs) = n rs)
    (tail : Handles o (obs ++ xs) (tr ++ [.call c r]) n a) :
    Handles o obs tr m a := by
  cases a with
  | none => exact tail
  | some out =>
    rcases tail with fault|⟨rs,cs,os,res,t,events,seen,observed,model,agree⟩
    · exact Or.inl fault
    refine Or.inr ⟨r::rs,.call c r::cs,xs++os,res,t,events,.cons h seen,?_,?_,agree⟩
    · rw [observed,List.append_assoc]
    · rw [step,model]; simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem Checks.advance (path : Gate.Linear p gas q) (same : q.observations = p.observations)
    (next : Checks o q tr m) : Checks o p tr m := by
  unfold Checks at *
  by_cases h : p.env.gas < gas
  · rw [path.low h]; exact .fault
  rw [path.paid (Nat.le_of_not_lt h),←same]
  exact next

end FormalEVM.Market.Route
