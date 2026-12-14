import FormalEVM.IR.Auto.Steps

namespace FormalEVM.IR.Auto
open EVM

variable {c : Bytes} {i : Input} {e : Storage.Env} {s t : Storage.State}
  {cap pc slot value : Nat} {xs : List Nat}

/-- The DSL tests for a forbidden write before reporting insufficient funds.
    Re-store a cached word on the failure edge. A warm no-op costs 100 but
    still needs 2301 gas. No other write or refund adjustment is necessary. -/
theorem warmFailure (p : Reached c i e s cap ⟨pc,slot::value::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0x55) (writable : e.static = false)
    (same : value = t.current slot) (warm : t.warm slot = true)
    (pad : Region.reject c (pc+1) = true) (room : xs.length ≤ 1022) :
    Finished c i e s (cap+2301+5) true [] s := by
  have price : Storage.writePrice t e slot value = 100 := by
    simp [Storage.writePrice,Storage.sstoreCost,same,warm]
  have q := p.trans (bound := 2301) (Storage.writeStep op writable (by omega))
    (by rw [price]; decide)
  exact q.abort pad room (Nat.le_refl _)

/-- With no common warm slot on the stack, LOG0 followed by REVERT has a
    fixed price and discards the temporary log. Only LOG0 requires a
    writable frame. -/
theorem logFailure (p : Reached c i e s cap ⟨pc,0::0::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0xa0) (writable : e.static = false)
    (pad : Region.reject c (pc+1) = true) (room : xs.length ≤ 1022) :
    Finished c i e s (cap+375+5) true [] s := by
  let tmp := {t with logs := t.logs ++ [Storage.Log.mk e.self [] []]}
  have q : Storage.Plain c i e ⟨pc,0::0::xs,[]⟩ t 375 ⟨pc+1,xs,[]⟩ tmp := by
    refine Storage.one ?_ (by simp; omega)
    simp only [Storage.step,step,op]
    change Storage.extra 0xa0 e ⟨pc,0::0::xs,[]⟩ t = _
    simp [Storage.extra,writable,Storage.extend,expand,slice,tmp]
  exact (p.fixed q).abort pad room (Nat.le_refl _)

theorem staticLog (p : Reached c i e s cap ⟨pc,0::0::xs,[]⟩ t)
    (op : (c[pc]?.getD 0).toNat = 0xa0) (static : e.static = true) :
    ∀ gas, Storage.run c i e gas s = (.exception,s) := by
  apply p.fail
  simp only [Storage.step,step,op]
  change Storage.extra 0xa0 e ⟨pc,0::0::xs,[]⟩ t = _
  simp [Storage.extra,static]

end FormalEVM.IR.Auto
