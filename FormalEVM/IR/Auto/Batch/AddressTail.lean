import FormalEVM.IR.Auto.ActionTable
import FormalEVM.IR.Auto.ProjectionWidths

namespace FormalEVM.IR.Auto.Batch.AddressTail
open EVM FrameProof

/- The witness is opaque to the kernel and has no native implementation.
   Only the symbolic-width rules below inspect its specification. -/
private noncomputable opaque packed (n : Nat) (f : Nat → Nat) :
    {xs : List Nat // xs = (List.range n).map f} := ⟨_, rfl⟩

private noncomputable def table (n : Nat) (f : Nat → Nat) := (packed n f).1
private theorem spec (n : Nat) (f : Nat → Nat) :
    table n f = (List.range n).map f := (packed n f).2

private theorem tableLength (n : Nat) (f : Nat → Nat) : (table n f).length = n := by
  simp only [spec, List.length_map, List.length_range]

private theorem tableRead {n k : Nat} (f : Nat → Nat) (h : k < n) :
    (table n f)[k]? = some (f k) := by
  rw [spec, List.getElem?_map, List.getElem?_range h]
  rfl

private theorem tableWrite (n k v : Nat) (f : Nat → Nat) :
    (table n f).set k v = table n (assign f k v) := by
  simp only [spec]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, assign, eq_comm]

private theorem tableWords (n : Nat) (f : Nat → Nat) :
    (∀ x ∈ table n f, x < modulus) ↔ ∀ k, k < n → f k < modulus := by
  simp only [spec, List.forall_mem_map, List.mem_range]

/-- Scalar slots followed by one entry for every address. Proofs only. -/
noncomputable def encode (xs : List Nat) (f : Nat → Nat) : List Nat :=
  xs ++ table (2^160) f

variable (xs : List Nat) (f : Nat → Nat) {k base : Nat}

@[simp] theorem length : (encode xs f).length = xs.length + 2^160 := by
  rw [encode, List.length_append, tableLength]

@[simp] theorem read (offset : base = xs.length) (h : k < 2^160) :
    (encode xs f)[base + k]? = some (f k) := by
  subst base
  rw [encode, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, tableRead _ h]

@[simp] theorem get (offset : base = xs.length) (h : k < 2^160)
    (hk : base + k < (encode xs f).length) : (encode xs f)[base + k] = f k := by
  exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (read xs f offset h))

@[simp] theorem write (k v : Nat) (offset : base = xs.length) :
    (encode xs f).set (base + k) v = encode xs (assign f k v) := by
  subst base
  rw [encode, List.set_append_right _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, tableWrite]
  rfl

/- With no scalar slots the optimizer can omit the addition. -/
@[simp] theorem readZero (h : k < 2^160) : (encode [] f)[k]? = some (f k) := by
  simpa only [Nat.zero_add] using (read [] f (base := 0) rfl h)

@[simp] theorem getZero (h : k < 2^160) (hk : k < (encode [] f).length) :
    (encode [] f)[k] = f k := by
  exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (readZero f h))

@[simp] theorem writeZero (k v : Nat) : (encode [] f).set k v = encode [] (assign f k v) := by
  simpa only [Nat.zero_add] using (write [] f k v (base := 0) rfl)

@[simp] theorem readScalar (h : k < xs.length) : (encode xs f)[k]? = xs[k]? := by
  rw [encode, List.getElem?_append_left h]

@[simp] theorem scalar (h : k < xs.length) (hk : k < (encode xs f).length) :
    (encode xs f)[k] = xs[k] := by
  simp only [encode, List.getElem_append_left h]

@[simp] theorem writeScalar (v : Nat) (h : k < xs.length) :
    (encode xs f).set k v = encode (xs.set k v) f := by
  rw [encode, List.set_append_left _ _ h]
  rfl

theorem store (fallback : Nat → Nat) (v : Nat) (offset : base = xs.length) (h : k < 2^160) :
    assign (overlay (encode xs f) fallback) (base + k) v =
      overlay (encode xs (assign f k v)) fallback := by
  subst base
  rw [storeOverlay _ _ _ _ (by rw [length]; exact Nat.add_lt_add_left h _), write _ _ _ _ rfl]

@[simp] theorem allWords : (∀ x ∈ encode xs f, x < modulus) ↔
    (∀ x ∈ xs, x < modulus) ∧ ∀ k, k < 2^160 → f k < modulus := by
  simp only [encode, List.forall_mem_append, tableWords]

@[simp] theorem words {σ : Type} (fields : σ → List Nat) (balances : σ → Nat → Nat) (s : σ) :
    Words (fun a => encode (fields a) (balances a)) s ↔
      Words fields s ∧ ∀ k, k < 2^160 → balances s k < modulus := by
  simp only [Words, allWords]

/- Replay smoke tests. A literal base must work after the compiler folds
   the length of the scalar prefix. -/
section
variable (a b v : Nat) (fallback : Nat → Nat)

example (h : k < 2^160) : overlay (encode [a,b] f) fallback (2+k) = f k := by
  simp [overlay, h]

example (h : k < 2^160) :
    assign (assign (overlay (encode [a,b] f) fallback) (2+k) v) 1 (b+v) =
      overlay (encode [a,b+v] (assign f k v)) fallback := by
  simp [store, h, storeOverlay]

example : (encode [a,b] f)[2 + (2^160-1)]? = some (f (2^160-1)) :=
  read [a,b] f rfl (by decide)

example (s : Nat × (Nat → Nat)) :
    Words (fun x : Nat × (Nat → Nat) => encode [x.1] x.2) s ↔
      s.1 < modulus ∧ ∀ i, i < 2^160 → s.2 i < modulus := by
  simp [Words]

end

end FormalEVM.IR.Auto.Batch.AddressTail
