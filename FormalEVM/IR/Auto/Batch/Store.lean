import FormalEVM.IR.Auto.Batch.Source

namespace FormalEVM.IR.Auto.Batch
open EVM Region Proof.Inventory.Boot

structure Binding where
  key : Nat
  src : Source

def apply (sender : Nat) (args : List Nat) : List Binding → Storage.State → Storage.State
  | [], s => s
  | b::bs, s => apply sender args bs (s.store {} b.key (b.src.value sender args))

def paid (sender : Nat) (args : List Nat) : List Binding → Storage.State → Nat
  | [], _ => 0
  | b::bs, s =>
    let x := b.src.value sender args
    b.src.fee + pushFee b.key + price s {} b.key x + paid sender args bs (s.store {} b.key x)

def endPC : List Binding → Nat → Nat
  | [], pc => pc
  | b::bs, pc => endPC bs (advance (b.src.endPC pc) b.key + 1)

def stores (c : Bytes) (offset arity : Nat) : List Binding → Nat → Bool
  | [], _ => true
  | b::bs, pc =>
    let atKey := b.src.endPC pc
    let atStore := advance atKey b.key
    b.src.checked c pc offset arity && checkedLiteral c atKey b.key &&
      site c atStore [.op 0x55] && stores c offset arity bs (atStore+1)

variable {c rt data : Bytes} {pc n sender addr k : Nat} {s : Storage.State}
    {i : Input} {bs : List Binding} {args : List Nat}

theorem untouched (free : k ∉ bs.map Binding.key) :
    (apply sender args bs s).current k = s.current k := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.mem_cons,not_or] at free
    rw [apply,ih free.2,Storage.State.store_other _ _ free.1]

theorem valid (start : s.Valid)
    (fit : ∀ b ∈ bs, b.src.value sender args < modulus) :
    (apply sender args bs s).Valid := by
  induction bs generalizing s with
  | nil => exact start
  | cons b bs ih =>
    rw [List.forall_mem_cons] at fit
    rw [apply]
    refine ih ?_ fit.2
    intro k h
    by_cases eq : k = b.key
    · simpa [Storage.State.store,Storage.State.touch,eq] using fit.1
    · rw [Storage.State.store_other _ _ eq]
      exact start k h

theorem refund (keys : (bs.map Binding.key).Nodup)
    (fresh : ∀ k ∈ bs.map Binding.key, s.current k = 0) :
    (apply sender args bs s).refund = s.refund := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.nodup_cons] at keys
    rw [List.map_cons,List.forall_mem_cons] at fresh
    rw [apply,ih keys.2]
    · by_cases zero : b.src.value sender args = 0 <;>
        simp [Storage.State.store, Storage.refundDelta, fresh.1, zero]
    · intro k hk
      have neq : k ≠ b.key := fun h => keys.1 (h ▸ hk)
      rw [Storage.State.store_other _ _ neq, fresh.2 _ hk]

theorem save (sender addr : Nat) (ok : stores c rt.length n bs pc = true)
    (full : data.length = 32*n) (suffix : Bytes := data) :
    let args := decode n data
    ∃ need, Storage.Path (c ++ suffix) i {caller := sender,self := addr}
      ⟨pc,[],rt ++ data⟩ s (paid sender args bs s) need
      ⟨endPC bs pc,[],rt ++ data⟩ (apply sender args bs s) ∧
      need ≤ paid sender args bs s + 2301 := by
  induction bs generalizing pc s with
  | nil => exact ⟨0,.refl _ _,Nat.zero_le _⟩
  | cons b bs ih =>
    simp only [stores,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨src,key⟩,op⟩,tail⟩ := ok
    have st := site.append op suffix
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at st
    let x := b.src.value sender (decode n data)
    have push := Source.push (sender := sender) (addr := addr) (s := s) (i := i) src full suffix
    have keyPath := pushMemory (i := i) (m := rt ++ data) (xs := [x])
      (checkedLiteral.append key suffix) (by change 1 < 1024; decide)
    have both := Storage.join push (Storage.Path.ofPure keyPath)
    have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
      (xs := []) (mem := rt ++ data) (k := b.key) (v := x) st.1 rfl (by decide)
    change Storage.Path _ _ _ _ _ (price s {} b.key x) (max 2301 (price s {} b.key x)) _
      (s.store {} b.key x) at put
    obtain ⟨_,rest,lim⟩ := ih (s := s.store {} b.key x) tail
    refine ⟨_, (both.trans put).trans rest, ?_⟩
    simp only [paid]
    dsimp only [x] at *
    omega

end FormalEVM.IR.Auto.Batch
