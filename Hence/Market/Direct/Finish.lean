import Hence.Market.Layout
import Hence.Market.Direct.Run
import Hence.DSL.Exchange.Trade.Spec

namespace Hence.Market.Direct
open World World.Execution
open Liquidity (Model Origin Live Prepared Answered encodedLog)
open DSL.Exchange.Full.Liquidity (Trace)
open DSL.Exchange.Full.Trade (accept)
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

private theorem tokenEncoding (pool : Address) (caller sold bought : Nat) :
    tokenPurchase pool.val caller sold bought =
      encodedLog pool "TokenPurchase" caller sold bought := by
  have hash : EVM.keccak "TokenPurchase(address,uint256,uint256)".toByteArray.toList =
      0xcd60aa75dea3072fbc07ae6d7d856b5dc5f4eee88854f5b4abf7b680ef8bc50f := by
    decide +kernel
  simp [tokenPurchase,encodedLog,hash]

private theorem ethEncoding (pool : Address) (caller sold bought : Nat) :
    ethPurchase pool.val caller sold bought =
      encodedLog pool "EthPurchase" caller sold bought := by
  have hash : EVM.keccak "EthPurchase(address,uint256,uint256)".toByteArray.toList =
      0x7f4091b46c33e918a0f3aa42307641d17bb67029427a5369e54b353984238705 := by
    decide +kernel
  simp [ethPurchase,encodedLog,hash]

variable {o : Origin} {p : Process} {tr : Trace} {m : Bytes} {sold bought n to : Nat}

private theorem finish {j : State} {name : String} {cost : Nat} {result : List Nat}
    (h : Live o p o.source)
    (out : eval o.entry p = Gate.finalResult o.entry p cost j
      (.returned (result.flatMap (EVM.write 32))))
    (store : (project j p.env.owner).current = (Liquidity.localState p).current)
    (unlock : j.ledger.state.transient p.env.owner 0 = 0)
    (kind : name = "TokenPurchase" ∨ name = "EthPurchase")
    (log : j.ledger.state.logs = p.journal.ledger.state.logs ++
      [encodedLog p.env.owner name p.env.sender.val sold bought]) :
    Checks o p tr (fun rs =>
      accept o.source false rs tr name p.env.sender.val sold bought result) := by
  unfold Checks
  rw [out,Gate.finalResult]
  split
  · exact .fault
  refine Or.inr ⟨[],[],[],.success result,o.source,
    [.log name [p.env.sender.val,sold,bought]],.nil,(List.append_nil _).symm,?_,?_,
    rfl,h.valid,?_,?_,?_⟩
  · simp only [List.append_nil]; rfl
  · rfl
  · rw [← h.same]; exact h.rep.same store
  · rw [← h.same]; exact unlock
  · refine ⟨p.journal.ledger.state.logs,name,p.env.sender.val,sold,bought,rfl,kind,?_⟩
    rw [← h.same]; exact log

theorem Checks.etherLog (h : Live o p o.source)
    (cpu : p.cpu = ⟨2368,[bought,sold,n,to],m⟩)
    (space : 32 ≤ m.length) :
    Checks o p tr (fun rs =>
      accept o.source false rs tr "TokenPurchase" p.env.sender.val sold bought
        (if p.env.data.length = 0 then [] else [n])) := by
  refine finish (j:=paid p sold bought)
    (cost:=if p.env.data.length = 0 then 2007 else 2030) h ?_ rfl ?_ (.inl rfl) ?_
  · rw [tokenPaid h.img cpu space h.rw]
    split <;> simp
  · change (if p.env.owner = p.env.owner ∧ (0 : Nat) = 0 then 0 else _) = 0
    simp
  · rw [← tokenEncoding]; rfl

theorem Checks.tokenLog (h : Live o p o.source)
    (cpu : p.cpu = ⟨Layout.ethPaid,[sold,bought,n,to],m⟩)
    (space : 32 ≤ m.length) :
    Checks o p tr (fun rs =>
      accept o.source false rs tr "EthPurchase" p.env.sender.val sold bought [n]) := by
  refine finish (j:=settled p sold bought) (cost:=2023) h ?_ rfl ?_ (.inr rfl) ?_
  · rw [ethPaid h.img cpu (by simp) space h.rw]; simp
  · change (if p.env.owner = p.env.owner ∧ (0 : Nat) = 0 then 0 else _) = 0
    simp
  · rw [← ethEncoding]; rfl

end Hence.Market.Direct
