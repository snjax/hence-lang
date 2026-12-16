import FormalEVM.IR.Auto.Batch.Store
import FormalEVM.IR.Auto.Genesis.Endow

namespace FormalEVM.IR.Auto.Batch
open EVM Region Proof.Inventory.Boot

/-- A constructor writes creator-owned fields (key = bank tag), then
    scalar slots. Both accept any supported constructor source. -/
structure Schedule where
  fixed : List Binding
  fields : List Binding

def Binding.resolve (sender : Nat) (b : Binding) : Binding :=
  ⟨Genesis.Endow.key sender b.key, b.src⟩

namespace Schedule

def atSender (p : Schedule) (sender : Nat) :=
  p.fields.map (Binding.resolve sender) ++ p.fixed

def after (fixed : List Binding) : List Binding → Nat → Nat
  | [], pc => endPC fixed pc
  | b::bs, pc => after fixed bs (b.src.endPC pc + 8)

def stores (c : Bytes) (offset arity : Nat) (fixed : List Binding) : List Binding → Nat → Bool
  | [], pc => Batch.stores c offset arity fixed pc
  | b::bs, pc =>
    b.src.checked c pc offset arity &&
      site c (b.src.endPC pc) [.lit 1 b.key,.lit 1 160,.op 0x1b,.op 0x33,.op 0x01,.op 0x55] &&
      stores c offset arity fixed bs (b.src.endPC pc + 8)

def pay (sender : Nat) (args : List Nat) (fixed : List Binding) : List Binding → Storage.State → Nat
  | [], s => paid sender args fixed s
  | b::bs, s =>
    let k := Genesis.Endow.key sender b.key
    let x := b.src.value sender args
    b.src.fee + 14 + price s {} k x + pay sender args fixed bs (s.store {} k x)

theorem save {c rt data : Bytes} {pc n : Nat} {s : Storage.State} {i : Input}
    {fixed fields : List Binding} (sender addr : Nat)
    (ok : stores c rt.length n fixed fields pc = true) (full : data.length = 32*n) :
    let args := decode n data
    ∃ need, Storage.Path (c ++ data) i {caller := sender,self := addr}
      ⟨pc,[],rt ++ data⟩ s (pay sender args fixed fields s) need
      ⟨after fixed fields pc,[],rt ++ data⟩
      (apply sender args (fields.map (Binding.resolve sender) ++ fixed) s) ∧
      need ≤ pay sender args fixed fields s + 2301 := by
  induction fields generalizing pc s with
  | nil => exact Batch.save sender addr ok full
  | cons b bs ih =>
    simp only [stores,Bool.and_eq_true] at ok
    obtain ⟨⟨src,index⟩,tail⟩ := ok
    let k := Genesis.Endow.key sender b.key
    let x := b.src.value sender (decode n data)
    have push := Source.push (sender := sender) (addr := addr) (s := s) (i := i) src full
    obtain ⟨key,op⟩ := Genesis.Endow.select (sender := sender) (addr := addr) (s := s)
      (i := i) (mem := rt ++ data) (n := x) (site.append index data)
    have both := Storage.join push key
    have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
      (xs := []) (mem := rt ++ data) (k := k) (v := x) op rfl (by decide)
    change Storage.Path _ _ _ _ _ (price s {} k x) (max 2301 (price s {} k x)) _
      (s.store {} k x) at put
    obtain ⟨_,rest,lim⟩ := ih (s := s.store {} k x) tail
    simp only [List.map_cons,List.cons_append,Binding.resolve,apply,after,pay] at *
    refine ⟨_, (both.trans put).trans rest, ?_⟩
    dsimp only [k,x] at *
    omega

end Schedule
end FormalEVM.IR.Auto.Batch
