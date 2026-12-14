import FormalEVM.Proof.Account.Deferred.Paths

namespace FormalEVM.Proof.Account.Deferred
open EVM
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {pre : Bytes} {dest : UInt8} {i : Input} {stk : List Nat}
  {cost n bad : Nat} {e : Storage.Env} {s : Storage.State}

theorem afterStore (reject : Cell.Deferred.Reject (pre ++ save dest) i dest)
    (ok : dest.toNat ∈ jumpdests (pre ++ save dest)) (small : stk.length ≤ 1) (n bad : Nat) :
    let overflow := decide (bad ≠ 0)
    ∃ f, Path (pre ++ save dest) i ⟨pre.length+3,bad::n::stk,[]⟩
      (if overflow then 18 else 26) f ∧
      step (pre ++ save dest) i f = .halt 0 overflow (if overflow then [] else write 32 n) := by
  let p := pre ++ saveOp
  have image : pre ++ save dest = p ++ (Cell.Deferred.gate dest ++ Cell.Deferred.send) := (List.append_assoc _ _ _).symm
  have h := Cell.Deferred.jump p dest i (n::stk) Cell.Deferred.send bad (by simp; omega) (image ▸ ok)
  rw [← image,show p.length = pre.length + 3 from List.length_append] at h
  by_cases nz : bad = 0
  · rw [ite_eq_left nz] at h
    let q := p ++ Cell.Deferred.gate dest
    have eq : pre ++ save dest = q ++ Cell.Deferred.send := image.trans (List.append_assoc _ _ _).symm
    obtain ⟨path,halt⟩ := Cell.Deferred.returned q i stk n small
    have len : q.length = pre.length + 3 + 3 := by rw [show q.length = p.length + 3 from List.length_append,
      show p.length = pre.length + 3 from List.length_append]
    rw [← eq,len] at path halt
    simp only [nz,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
    rw [nz] at h
    exact ⟨_,h.trans path,halt⟩
  · rw [ite_eq_right nz] at h
    obtain ⟨path,halt⟩ := reject (n::stk) (by simp; omega)
    simp only [decide_eq_true nz,ite_true]
    exact ⟨_,h.trans path,halt⟩

theorem stored (reject : Cell.Deferred.Reject (pre ++ save dest) i dest)
    (ok : dest.toNat ∈ jumpdests (pre ++ save dest)) (small : stk.length ≤ 1)
    (body : Storage.Plain (pre ++ save dest) i e {} s cost
      ⟨pre.length,bad::n::stk,[]⟩ (s.touch e.caller)) (gas : Nat) :
    Storage.run (pre ++ save dest) i e gas s = pending s e (cost+5) n gas (decide (bad ≠ 0)) := by
  have p := Storage.join body (prepare pre dest i stk e _ bad n small)
  have step := writeStep pre dest i stk e (s.touch e.caller) bad n
  cases ro : e.static
  · let fee := Storage.sstoreCost true (e.original e.caller) (s.current e.caller) n
    let last := if decide (bad ≠ 0) then 18 else 26
    rw [ro,ite_eq_right (by decide),warmStore] at step
    rw [show (s.touch e.caller).warm e.caller = true by simp [Storage.State.touch],show (s.touch e.caller).current e.caller = s.current e.caller from rfl] at step
    have positive : 0 < fee := by
      unfold fee Storage.sstoreCost
      rw [ite_eq_left rfl]
      split
      · decide
      split <;> decide
    obtain ⟨f,path,halt⟩ := afterStore reject ok small n bad
    have tail := Storage.Path.cons step ⟨positive,by simp; omega⟩ (Storage.Path.ofPure path)
    have done := Storage.finish (p.trans tail) (Storage.step_halt halt) gas
    have need : max (max (cost+5) (cost+5 + max 2301 (fee + last)))
        (cost+5 + (fee + last) + 0) = cost+5 + max 2301 (fee + last) := by omega
    rw [need] at done
    unfold last fee at done
    cases flag : decide (bad ≠ 0) <;> rw [flag] at done <;>
      simpa only [pending,ro,Bool.false_or,decide_eq_true_eq,Nat.add_zero,Nat.add_assoc,
        Bool.false_eq_true,↓reduceIte] using done
  · rw [ro,ite_eq_left rfl] at step
    simpa only [pending,ro,Bool.true_or,↓reduceIte] using Storage.fail p step gas

end FormalEVM.Proof.Account.Deferred
