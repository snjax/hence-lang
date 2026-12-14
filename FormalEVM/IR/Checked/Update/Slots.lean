import FormalEVM.IR.Checked.Stack
import FormalEVM.IR.Bounded

/-! Read and write a sequence of slots at any PC. The read prefix preserves
    the entire incoming stack. Writes consume one word each. A separate
    minimum budget records every SSTORE stipend condition. -/
namespace FormalEVM.IR.Checked.Slots
open EVM IR.Region

def sequence (c : Bytes) (op : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | pc, k::ks => sees c pc [.lit (size k) k, .op op] &&
    sequence c op (pc+1+size k+1) ks

def endPC : Nat → List Nat → Nat
  | pc, [] => pc
  | pc, k::ks => endPC (pc+1+size k+1) ks

def warm (s : Storage.State) : List Nat → Storage.State
  | [] => s
  | k::ks => warm (s.touch k) ks

def readCost (s : Storage.State) : List Nat → Nat
  | [] => 0
  | k::ks => pushFee k + Storage.sloadCost (s.warm k) + readCost (s.touch k) ks

variable {c : Bytes} {i : Input} {mem : Bytes} {s : Storage.State} {e : Storage.Env}
  {pc : Nat} {ks xs tail : List Nat}

private theorem pushSlot {k : Nat} (op : (c[pc]?.getD 0).toNat = 95+size k)
    (n : read (size k) (c.drop (pc+1)) = k) (room : xs.length < 1024) :
    Path c i ⟨pc,xs,mem⟩ (pushFee k) ⟨pc+1+size k,k::xs,mem⟩ := by
  refine Path.cons (push op n) (by simp [pushFee];split <;> omega) (.refl _)

theorem load (ok : sequence c 0x54 pc ks = true) (room : ks.length + xs.length ≤ 1024) :
    Storage.Plain c i e ⟨pc,xs,mem⟩ s (readCost s ks)
      ⟨endPC pc ks,(ks.reverse.map s.current) ++ xs,mem⟩ (warm s ks) := by
  induction ks generalizing s pc xs with
  | nil => simp [endPC,warm,readCost]; exact .refl _ _
  | cons k ks ih =>
    simp only [sequence,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨op,n⟩,ld,_⟩,rest⟩ := ok
    simp only [List.length_cons] at room
    simp only [endPC,warm,readCost,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    refine Storage.join (Storage.join (Storage.Path.ofPure (pushSlot op n (by omega)))
      (Storage.loadStep ld (by omega))) ?_
    exact ih rest (by simp;omega)

@[simp] theorem warm_current (s : Storage.State) (ks : List Nat) :
    (warm s ks).current = s.current := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (s.touch k)

structure Charge where
  cost : Nat
  need : Nat
  post : Storage.State

def commit (e : Storage.Env) (s : Storage.State) : List Nat → List Nat → Charge
  | k::ks, v::vs =>
    let fee := Storage.writePrice s e k v
    let after := commit e (s.store e k v) ks vs
    ⟨pushFee k + fee + after.cost,
      max (max (pushFee k) (pushFee k + max 2301 fee)) (pushFee k + fee + after.need),
      after.post⟩
  | _, _ => ⟨0,0,s⟩

theorem store (ok : sequence c 0x55 pc ks = true)
    (count : xs.length = ks.length) (room : xs.length + tail.length < 1024)
    (write : e.static = false ∨ ks = []) :
    Storage.Path c i e ⟨pc,xs++tail,mem⟩ s (commit e s ks xs).cost (commit e s ks xs).need
      ⟨endPC pc ks,tail,mem⟩ (commit e s ks xs).post := by
  induction ks generalizing s pc xs with
  | nil =>
    have h := List.eq_nil_of_length_eq_zero count
    subst xs
    exact .refl _ _
  | cons k ks ih =>
    obtain _|⟨v,vs⟩ := xs
    · simp at count
    simp only [sequence,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨op,n⟩,st,_⟩,rest⟩ := ok
    have rw := write.resolve_right (by simp)
    simp only [List.length_cons] at room count
    simp only [commit,List.cons_append,endPC]
    refine (Storage.Path.trans (Storage.Path.ofPure (pushSlot op n (by simp;omega)))
      (Storage.writeStep st rw (by simp;omega))).trans ?_
    exact ih rest (by omega) (by omega) (.inl rw)

theorem static {k v : Nat} (ok : sequence c 0x55 pc (k::ks) = true)
    (bad : e.static = true) (room : (v::xs).length < 1024) :
    ∃ f, Storage.Plain c i e ⟨pc,v::xs,mem⟩ s (pushFee k) f s ∧
      Storage.step c i e f s = .exception := by
  simp only [sequence,sees,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨op,n⟩,st,_⟩,_⟩ := ok
  exact ⟨_,Storage.Path.ofPure (pushSlot op n room),Storage.staticWrite st bad⟩

end FormalEVM.IR.Checked.Slots
