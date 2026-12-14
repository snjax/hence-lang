import FormalEVM.IR.Moves

namespace FormalEVM.IR.Region
open EVM
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

variable {c : Bytes} {pc src dst dest x paid : Nat} {i : Input}
  {s : Storage.State} {e : Storage.Env}

theorem twoWrites {a b d f : Frame} {t u v w : Storage.State} {g k j : Nat}
    (pre : Storage.Plain c i e {} s paid a t)
    (w1 : Storage.Path c i e a t g (max 2301 g) b u)
    (add : Storage.Plain c i e b u k d v)
    (w2 : Storage.Path c i e d v j (max 2301 j) f w)
    (stop : step c i f = .halt 0 false []) (gas : Nat) :
    Storage.run c i e gas s =
      if gas < max (paid+2301) (paid+g+k + max 2301 j) then (.exception,s)
      else (.done false [] (gas-(paid+g+k+j)),w) := by
  have path := ((pre.trans w1).trans add).trans w2
  have fin := Storage.finish path (Storage.step_halt stop) gas
  rw [limit] at fin
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at fin
  exact fin

namespace Encoding

variable {fmt : Encoding}

theorem spend (ok : fmt.credit c (pc+1) dst = true) (w : (c[pc]?.getD 0).toNat = 0x55)
    (mode : e.static = false)
    (room : (reduced s e src (amount i)).current dst + amount i < modulus)
    (before : Storage.Plain c i e {} s (fmt.inquiry s paid src + (9+fmt.fee src))
      ⟨pc,[src,s.current src - amount i,amount i,x],[]⟩ (s.touch src)) (gas : Nat) :
    Storage.run c i e gas s =
      if gas < (fmt.budget s e paid src dst (amount i)).need then (.exception,s)
      else (.done false [] (gas-(fmt.budget s e paid src dst (amount i)).spent),
        moved s e src dst (amount i)) := by
  obtain ⟨add,w',z⟩ := more (e := e) (x := x) (i := i) ok room
  have stop : step c i ⟨fmt.addPC (pc+1) dst+1,[x],[]⟩ = .halt 0 false [] := by simp only [step,z]
  exact twoWrites before (store w mode (by simp)) add (store w' mode (by simp)) stop gas

theorem execute (ok : fmt.transfer c pc src dst dest = true) (bad : reject c dest = true)
    (fit : s.current src < modulus) (sep : src ≠ dst)
    (room : amount i ≤ s.current src → s.current dst + amount i < modulus)
    (p : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (gas : Nat) :
    Storage.run c i e gas s = fmt.result s e paid src dst (amount i) gas := by
  simp only [transfer,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,d⟩,f⟩ := ok
  have left := Storage.join (fetched p a) (Storage.Path.ofPure (funded b bad))
  by_cases le : amount i ≤ s.current src
  · rw [ite_eq_left le] at left
    obtain ⟨sub,w⟩ := less (x := x) (i := i) d fit le
    have before := Storage.join left (Storage.Path.ofPure sub)
    cases mode : e.static
    · have right : (reduced s e src (amount i)).current dst + amount i < modulus := by
        unfold reduced
        rw [Storage.State.store_other _ _ (Ne.symm sep)]
        exact room le
      simp only [result,le,mode,Bool.false_eq_true,↓reduceIte]
      exact spend (pc := fmt.subPC (fmt.debitPC pc src) src) (paid := paid) f w mode right before gas
    · simp only [result,le,mode,↓reduceIte]
      exact Storage.fail before (violation w mode) gas
  · rw [ite_eq_right le] at left
    rw [result,ite_eq_right le]
    exact abort bad (by simp) left gas

end Encoding

theorem execute (ok : transfer c pc src dst dest = true) (bad : reject c dest = true)
    (fit : s.current src < modulus) (sep : src ≠ dst)
    (room : amount i ≤ s.current src → s.current dst + amount i < modulus)
    (p : Storage.Plain c i e {} s paid ⟨pc,[x],[]⟩ s) (gas : Nat) :
    Storage.run c i e gas s = result s e paid src dst (amount i) gas :=
  Encoding.execute ok bad fit sep room p gas

end FormalEVM.IR.Region
