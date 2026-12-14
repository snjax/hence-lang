import FormalEVM.Market.Liquidity.Locked
import FormalEVM.Market.Liquidity.Events

namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace)
set_option maxHeartbeats 2600000
set_option maxRecDepth 48000

theorem encodedUnit (pool : Address) (x y z : Nat) :
    encodedLog pool "Transfer" x y z = unitLog pool x y z := by
  have h : LP.topic "Transfer" = transferTag := by decide +kernel
  rw [encodedLog,ite_eq_left rfl,h]; rfl

theorem encodedAdd (pool : Address) (x y z : Nat) :
    encodedLog pool "AddLiquidity" x y z = poolLog pool addTag x y z := by
  have h : EVM.keccak ("AddLiquidity" ++ "(address,uint256,uint256)").toUTF8.toList = addTag := by
    decide +kernel
  rw [encodedLog,ite_eq_right (by decide),h]; rfl

theorem encodedRemove (pool : Address) (x y z : Nat) :
    encodedLog pool "RemoveLiquidity" x y z = poolLog pool removeTag x y z := by
  have h : EVM.keccak ("RemoveLiquidity" ++ "(address,uint256,uint256)").toUTF8.toList = removeTag := by
    decide +kernel
  rw [encodedLog,ite_eq_right (by decide),h]; rfl

variable {o : Origin} {p : Process} {s : DSL.State} {fee eth tokens minted : Nat}
    {tr : Trace} {model : Model}

def issueEvents (p : Process) (tokens minted : Nat) : Trace :=
  [.log "AddLiquidity" [holder p,p.env.value,tokens],.log "Transfer" [0,holder p,minted]]

def refundEvents (p : Process) (eth tokens : Nat) : Trace :=
  [.log "RemoveLiquidity" [holder p,eth,tokens],.log "Transfer" [holder p,0,Exchange.amount p.env]]

theorem Handles.success {j : State} {events : Trace} {ns : List Nat}
    (h : Live o p s) (resp : model [] = some (⟨.success ns,tr ++ events⟩,s))
    (storage : (project j p.env.owner).current = (localState p).current)
    (free : j.ledger.state.transient p.env.owner 0 = 0)
    (logs : Pairs p.env.owner events j.ledger.state.logs) :
    Handles o p.observations tr model (Gate.finalResult o.entry p fee j
      (.returned (ns.flatMap (EVM.write 32)))) := by
  unfold Gate.finalResult
  split
  · exact .fault
  refine Or.inr ⟨[],[],[],.success ns,s,events,.nil,by simp,by simpa using resp,
    rfl,h.valid,?_,?_,?_⟩
  · rw [←h.same]; exact h.rep.same storage
  · rw [←h.same]; exact free
  · rw [←h.same]; exact logs

theorem Handles.issue (h : Live o p s)
    (resp : model [] = some (⟨.success [minted],tr ++ issueEvents p tokens minted⟩,s)) :
    Handles o p.observations tr model (Gate.finalResult o.entry p fee (addEnd p tokens minted)
      (.returned (EVM.write 32 minted))) := by
  have done := Handles.success (fee:=fee) (j:=addEnd p tokens minted) h resp rfl
    (by simp [addEnd,writeTransient]) (by
      refine ⟨p.journal.ledger.state.logs,"AddLiquidity",holder p,p.env.value,tokens,0,holder p,minted,rfl,?_⟩
      rw [encodedAdd,encodedUnit]; rfl)
  simpa using done

theorem Handles.refund (h : Live o p s)
    (resp : model [] = some (⟨.success [eth,tokens],tr ++ refundEvents p eth tokens⟩,s)) :
    Handles o p.observations tr model (Gate.finalResult o.entry p fee (removeEnd p eth tokens)
      (.returned (EVM.write 32 eth ++ EVM.write 32 tokens))) := by
  have done := Handles.success (fee:=fee) (j:=removeEnd p eth tokens) h resp rfl
    (by simp [removeEnd,writeTransient]) (by
      refine ⟨p.journal.ledger.state.logs,"RemoveLiquidity",holder p,eth,tokens,holder p,0,
        Exchange.amount p.env,rfl,?_⟩
      rw [encodedRemove,encodedUnit]; rfl)
  simpa using done

end FormalEVM.Market.Liquidity
