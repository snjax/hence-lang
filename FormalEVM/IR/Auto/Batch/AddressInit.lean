import FormalEVM.IR.Auto.Batch.AddressTail
import FormalEVM.IR.Auto.Batch.Meaning

namespace FormalEVM.IR.Auto.Batch.AddressTail
open EVM

/-- Exact scalar storage already requires zero at every unallocated key.
    Extending it by an all-zero address table leaves the storage unchanged. -/
theorem exactZero {xs : List Nat} {s : Storage.State} {f : Nat → Nat}
    (slots : Timed.Exact xs s) (zero : f = fun _ => 0) : Timed.Exact (encode xs f) s := by
  refine Eq.trans slots ?_
  funext i
  unfold FrameProof.overlay
  by_cases scalar : i < xs.length
  · rw [readScalar _ _ scalar]
  rw [List.getElem?_eq_none (Nat.le_of_not_gt scalar)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt scalar)
  by_cases inside : k < 2^160
  · rw [read xs f rfl inside, zero]
    rfl
  rw [List.getElem?_eq_none (by rw [length]; exact Nat.add_le_add_left (Nat.le_of_not_gt inside) _)]

/-- Reuse a scalar deployment certificate. The constructor proves the zero
    condition separately, so no address enumeration enters the bytecode check. -/
theorem deploy {σ : Type} {init code : Bytes} {plan : Timed.Plan}
    {ctor : DSL.Fixed.Constructor σ} {fields : σ → List Nat}
    {balances : σ → Nat → Nat} {Safe : σ → Prop}
    (v : Timed.Verified init code plan ctor fields
      (fun s => Safe s ∧ balances s = fun _ => 0)) :
    Timed.Verified init code plan ctor (fun s => encode (fields s) (balances s)) Safe := by
  refine ⟨v.bytes, v.size, v.abi, ?_⟩
  intro r args len
  have h := v.link r args len
  split
  · next admitted =>
    rw [ite_eq_left admitted] at h
    obtain ⟨a, done, slots, valid, safe, zero⟩ := h
    exact ⟨a, done, exactZero slots zero, valid, safe⟩
  · next denied =>
    rwa [ite_eq_right denied] at h

end FormalEVM.IR.Auto.Batch.AddressTail
