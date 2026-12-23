import Hence.ThreePool.MoveBudgets
import Hence.ThreePool.ReadBudgets
import Hence.ThreePool.LocalFrames
import Hence.IR.Auto.Batch.JournalSettlement

/-! Export a single receipt theorem quantified over the source ABI. The
mutable forecast uses the rows inferred from the certified trace groups,
independently of the frame price table. -/
namespace Hence.ThreePool
open IR.Auto IR.Auto.Batch JournalReplay Participants DSL.ThreePool ProjectReplay
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def settlementRows := [LocalFrames.selected, remoteRows, ReadGas.Shares.selected, MoveForecast.mutableRows]

theorem allMethods {peers : Images} {txs : List Transaction} {roots : List Root}
    {token : World.Address} {books : List Book} {requests : List ServiceReplay.Request}
    {initial : DSL.State} {bs : List Timed.Calls.Local.Budget}
    (locals : LocalAfter ThreePool.init code methods groups storage Ready peers txs roots token books
      requests LocalFrames.selected bs)
    (reads : ReadForecast.After peers txs roots token books requests initial)
    (moves : MoveForecast.After peers txs roots token books requests initial) :
    ∀ d ∈ methods, RowSettles ThreePool.init code storage Ready peers txs roots token books requests d := by
  refine allRows (parts := settlementRows) (by decide +kernel) ?_
  simp only [settlementRows,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,by simp⟩
  · intro d member
    exact locals.2.row fun _ _ _ _ _ rows _ _ _ env => settleLocalRow rows member env
  · intro d member
    apply PrefixResult.row reads
    intro who qs owner k s h live i _ env
    obtain ⟨_,_,coins,_⟩ := h
    obtain ⟨r,done⟩ := coins.total live _ member i env
    exact Settled.ofRead (coins.replay i r done)
  · intro d member
    apply PrefixResult.row reads
    intro who qs owner k s h _ i _ env
    obtain ⟨_,_,_,_,_,_,_,_,shares⟩ := h
    obtain ⟨r,done⟩ := shares.total trivial _ member i env
    exact Settled.ofRead (shares.replay i r done)
  · intro d member
    apply PrefixResult.row moves
    intro who qs owner k s h live i sender env
    obtain ⟨_,_,_,_,_,_,writes⟩ := h
    obtain ⟨r,done⟩ := writes.total live _ member i sender env
    exact Settled.ofMove (writes.replay i r done)

end Hence.ThreePool
