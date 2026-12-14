import FormalEVM.Proof.Cell.Deferred.Arithmetic
import FormalEVM.Proof.Account.Deferred.Store

namespace FormalEVM.Proof.Account.Deferred
open EVM
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {pre b : Bytes} {dest : UInt8} {i : Input} {stk : List Nat} {m : DSL.Method}
  {cost n bad invalid fee peak v : Nat} {e : Storage.Env} {s : Storage.State} {mixed : Bool}

private theorem accepted (reject : Cell.Deferred.Reject (pre ++ save dest) i dest)
    (ok : dest.toNat ∈ jumpdests (pre ++ save dest)) (small : stk.length ≤ 1)
    (body : Storage.Plain (pre ++ save dest) i e {} s cost
      ⟨pre.length,bad::n::stk,[]⟩ (s.touch e.caller))
    (low : n = v % modulus) (check : bad = 0 ↔ v < modulus) (gas : Nat) :
    Storage.run (pre ++ save dest) i e gas s =
      pending s e (cost+5) (v % modulus) gas (decide (modulus ≤ v)) := by
  rw [stored reject ok small body]
  simp only [ne_eq,check,Nat.not_lt,low]

def gateCost (mixed : Bool) := if mixed then 13 else 0

theorem result (reject : Cell.Deferred.Reject (pre ++ suffix mixed dest) i dest)
    (ok : dest.toNat ∈ jumpdests (pre ++ suffix mixed dest)) (small : stk.length ≤ 1)
    (body : Storage.Plain (pre ++ suffix mixed dest) i e {} s (cost + load s e.caller + fee)
      ⟨pre.length,Cell.Deferred.flags mixed invalid bad n stk,[]⟩ (s.touch e.caller))
    (expr : DSL.Expr) (value : Cell.Deferred.Residue (s.current e.caller) (x i) expr invalid bad n)
    (total : mixed = false → invalid = 0) (gas : Nat) :
    Storage.run (pre ++ suffix mixed dest) i e gas s =
      delayed (cost + gateCost mixed + 18) s e fee gas
        (expr.eval {args := [s.current e.caller,x i]}) := by
  cases mixed
  · obtain ⟨v,eq,low,check⟩ := value.present (total rfl)
    change Storage.Plain (pre ++ save dest) i e {} s _
      ⟨pre.length,bad::n::stk,[]⟩ (s.touch e.caller) at body
    have done := accepted reject ok small body low check gas
    rw [eq,delayed]
    rw [show cost + gateCost false + 18 - 13 + load s e.caller + fee = cost + load s e.caller + fee + 5 by
      simp [gateCost]; omega]
    exact done
  · let p := pre ++ Cell.Deferred.gate dest
    have image : pre ++ suffix true dest = p ++ save dest := (List.append_assoc _ _ _).symm
    change Storage.Plain (pre ++ (Cell.Deferred.gate dest ++ save dest)) i e {} s _
      ⟨pre.length,invalid::bad::n::stk,[]⟩ (s.touch e.caller) at body
    have branch := Cell.Deferred.jump pre dest i (bad::n::stk) (save dest) invalid (by simp; omega) ok
    have path := Storage.join body (Storage.Path.ofPure branch)
    change Storage.Plain (pre ++ suffix true dest) i e {} s _ _ _ at path
    have price : cost + gateCost true + 18 - 13 + load s e.caller + fee = cost + load s e.caller + fee + 13 + 5 := by
      simp [gateCost]; omega
    by_cases valid : invalid = 0
    · obtain ⟨v,eq,low,check⟩ := value.present valid
      rw [ite_eq_left valid,show pre.length+3 = p.length by simp [p,Cell.Deferred.gate],image] at path
      rw [image] at reject ok ⊢
      rw [eq,delayed,price]
      exact accepted reject ok small path low check gas
    · rw [ite_eq_right valid] at path
      obtain ⟨tail,halt⟩ := reject (bad::n::stk) (by simp; omega)
      rw [value.absent valid,delayed,price]
      exact Storage.stop (Storage.join path (Storage.Path.ofPure tail)) (Storage.step_halt halt) gas

theorem update (reject : Cell.Deferred.Reject (pre ++ (b ++ suffix mixed dest)) i dest)
    (ok : dest.toNat ∈ jumpdests (pre ++ (b ++ suffix mixed dest))) (small : stk.length ≤ 1)
    (head : Storage.Plain (pre ++ (b ++ suffix mixed dest)) i e {} s (cost + load s e.caller)
      ⟨pre.length,s.current e.caller::x i::stk,[]⟩ (s.touch e.caller))
    (inline : Cell.Deferred.InlineLast mixed m b fee peak) (room : stk.length + peak ≤ 1024)
    (word : s.current e.caller < modulus) (gas : Nat) :
    Storage.run (pre ++ (b ++ suffix mixed dest)) i e gas s =
      delayed (cost + gateCost mixed + 18) s e fee gas
        (m.result.eval {args := [s.current e.caller,x i]}) := by
  obtain ⟨invalid,bad,n,value,total,op⟩ := inline.execute (s.current e.caller) (x i) word (xWord i)
    pre (suffix mixed dest) [] i stk room
  have body := Storage.join head (Storage.Path.ofPure op)
  rw [← List.append_assoc] at reject ok body ⊢
  rw [← List.length_append] at body
  exact result reject ok small body _ value total gas

end FormalEVM.Proof.Account.Deferred
