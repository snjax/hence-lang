import FormalEVM.IR.Auto.Remote.Sparse
import FormalEVM.IR.Auto.Eventful

/-! LOG0 through LOG4 over arbitrary byte ranges. Log entries are appended
in execution order. The word representation of the continuation requires
a whole-word end only when the accessed region grows the memory. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 800000

namespace Journal

def record (self count : Nat) (rest : List Nat) (mem : EVM.Bytes) (off size : Nat)
    (s : Storage.State) : Storage.State :=
  {s with logs := s.logs ++ [⟨self,rest.take count,slice mem off size⟩]}

def price (count : Nat) (mem : EVM.Bytes) (off size : Nat) :=
  375 + 375*count + 8*size + expand mem off size

variable {pc k off n : Nat} {xs ws : List Nat} {t : Storage.State}

/-- Exact bytes and gas, including unaligned zero-extended payloads.
No ABI well-formedness assumption is needed for this machine step. -/
theorem step {c : EVM.Bytes} {e : Storage.Env} {i : Input} {mem : EVM.Bytes}
    (op : (c[pc]?.getD 0).toNat = 160+k) (count : k ≤ 4)
    (slots : k ≤ xs.length) (rw : e.static = false) :
    Storage.step c i e ⟨pc,off::n::xs,mem⟩ t =
      .next (price k mem off n) 0 ⟨pc+1,xs.drop k,Storage.extend mem off n⟩
        (record e.self k xs mem off n t) := by
  have extra : Storage.step c i e ⟨pc,off::n::xs,mem⟩ t =
      Storage.extra (160+k) e ⟨pc,off::n::xs,mem⟩ t := by
    have arity : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases arity with h|h|h|h|h <;> simp only [Storage.step,EVM.step,op,h] <;> rfl
  rw [extra,Nat.add_comm 160]
  simp [Storage.extra,rw,show 160 ≤ k+160 by omega,show k+160 ≤ 164 by omega,
    Nat.not_lt.mpr slots,price,record]

def fits (ws : List Nat) (off n : Nat) :=
  n = 0 ∨ off+n ≤ 32*ws.length ∨ (off+n)%32 = 0

def grow (ws : List Nat) (off n : Nat) :=
  if n = 0 ∨ off+n ≤ 32*ws.length then ws
  else ws ++ List.replicate ((off+n)/32 - ws.length) 0

theorem expanded (fitsWord : fits ws off n) :
    Storage.extend (payload ws) off n = payload (grow ws off n) := by
  rw [Storage.extend,grow,payload_size]
  split
  · rfl
  · unfold fits at fitsWord
    rw [show ∀ a b, payload (a ++ b) = payload a ++ payload b from
      fun _ _ => List.flatMap_append,Sparse.zeros,Nat.mul_sub]
    rw [show 32*((off+n)/32) = off+n by omega]

/-- A symbolic window is specified in words but certified for the physical
byte slice. Unwritten positions are zero even when off is beyond MSIZE. -/
theorem window (ws : List Nat) (atWord size : Nat) :
    slice (payload ws) (32*atWord) (32*size) =
      payload ((ws.drop atWord).take size ++
        List.replicate (size-(ws.drop atWord).length) 0) := by
  rw [slice,Sparse.dropped]
  have head (ys : List Nat) : (payload ys).take (32*size) = payload (ys.take size) := by
    by_cases h : size ≤ ys.length
    · have eq : payload ys = payload (ys.take size) ++ payload (ys.drop size) := by
        simp only [payload,←List.flatMap_append,List.take_append_drop]
      have len : (payload (ys.take size)).length = 32*size := by simp [Nat.min_eq_left h]
      rw [eq,←len,List.take_left]
    · rw [List.take_of_length_le (by rw [payload_size]; omega),
        List.take_of_length_le (by omega)]
  rw [head,payload_size,List.length_take,show ∀ a b, payload (a ++ b) = payload a ++ payload b
    from fun _ _ => List.flatMap_append,Sparse.zeros,Nat.mul_sub]
  rw [show 32*size - 32*min size (ws.drop atWord).length =
      32*size - 32*(ws.drop atWord).length by omega]

end Journal

theorem Within.log {j entry : State} {f : World.Frame} {K : Process → Prop} {budget : Nat}
    {pc k off n : Nat} {xs ws : List Nat} {t : Storage.State}
    (tail : Within j f true entry K budget (pc+1) (xs.drop k) (Journal.grow ws off n)
      (Journal.record f.owner.val k xs (payload ws) off n t))
    (ready : Ready j f true)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 160+k)
    (count : k ≤ 4) (slots : k ≤ xs.length) (room : (xs.drop k).length ≤ 1024)
    (fitsWord : Journal.fits ws off n) :
    Within j f true entry K (Journal.price k (payload ws) off n + budget) pc (off::n::xs) ws t := by
  rw [← Nat.max_zero (Journal.price k (payload ws) off n)]
  refine tail.localOp (g := Journal.price k (payload ws) off n) (guard := 0) ?_
    (fun free => by contradiction) (by unfold Journal.price; omega) room
  rw [Journal.step op count slots (ready.writable rfl),Journal.expanded fitsWord]
  rfl

theorem Through.log {j : State} {f : World.Frame} {transport : Relay}
    {pc k off n : Nat} {xs ws : List Nat} {t : Storage.State}
    (tail : Through j f true transport (pc+1) (xs.drop k) (Journal.grow ws off n)
      (Journal.record f.owner.val k xs (payload ws) off n t))
    (ready : Ready j f true)
    (op : ((j.ledger.code f.codeAt)[pc]?.getD 0).toNat = 160+k)
    (count : k ≤ 4) (slots : k ≤ xs.length) (room : (xs.drop k).length ≤ 1024)
    (fitsWord : Journal.fits ws off n) :
    Through j f true transport pc (off::n::xs) ws t := by
  exact Within.forget (transport:=transport)
    (Within.log (Within.stop tail) ready op count slots room fitsWord)

end FormalEVM.IR.Auto.FrameProof.Remote
