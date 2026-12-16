import FormalEVM.IR.Auto.Batch.Credits
import FormalEVM.IR.Auto.Batch.Pairwise
import FormalEVM.IR.Auto.Batch.Store
import FormalEVM.IR.Auto.Genesis.Endow

namespace FormalEVM.IR.Auto.Batch
open EVM Region Proof.Inventory.Boot

/-- An entity write is indexed by an address-valued constructor source.
    Resolve it only after ABI validation, in the same frame as its value. -/
structure FieldBinding where
  key : Nat
  owner : Source
  src : Source
  prior : Credits.Terms := []

structure Schedule where
  fixed : List Binding
  fields : List FieldBinding
  distinct : Pairwise.Pairs := []

def FieldBinding.amount (sender : Nat) (args : List Nat) (b : FieldBinding) :=
  Credits.value sender args b.owner b.prior (b.src.value sender args)

def FieldBinding.resolve (sender : Nat) (args : List Nat) (b : FieldBinding) : Binding :=
  ⟨Genesis.Endow.key (b.owner.value sender args) b.key, .lit (b.amount sender args)⟩

def FieldBinding.basePC (b : FieldBinding) (pc : Nat) :=
  Credits.after b.owner b.prior (b.src.endPC pc)

def FieldBinding.addPC (b : FieldBinding) (pc : Nat) := b.owner.endPC (b.basePC pc + 5)

namespace Schedule

def atSender (p : Schedule) (sender : Nat) (args : List Nat) :=
  p.fields.map (FieldBinding.resolve sender args) ++ p.fixed

def after (fixed : List Binding) : List FieldBinding → Nat → Nat
  | [], pc => endPC fixed pc
  | b::bs, pc => after fixed bs (b.addPC pc + 2)

def stores (c : Bytes) (offset arity : Nat) (fixed : List Binding) : List FieldBinding → Nat → Bool
  | [], pc => Batch.stores c offset arity fixed pc
  | b::bs, pc =>
    b.src.checked c pc offset arity &&
      Credits.checked c offset arity b.owner b.prior (b.src.endPC pc) &&
      site c (b.basePC pc) [.lit 1 b.key,.lit 1 160,.op 0x1b] &&
      b.owner.checked c (b.basePC pc + 5) offset arity &&
      site c (b.addPC pc) [.op 0x01,.op 0x55] &&
      stores c offset arity fixed bs (b.addPC pc + 2)

def pay (sender : Nat) (args : List Nat) (fixed : List Binding) : List FieldBinding → Storage.State → Nat
  | [], s => paid sender args fixed s
  | b::bs, s =>
    let k := Genesis.Endow.key (b.owner.value sender args) b.key
    let x := b.amount sender args
    b.src.fee + Credits.pay b.owner b.prior + 9 + b.owner.fee + 3 + price s {} k x + pay sender args fixed bs (s.store {} k x)

private theorem bank {pc tag x sender addr : Nat} {c mem : Bytes} {s : Storage.State} {i : Input}
    (h : sees c pc [.lit 1 tag,.lit 1 160,.op 0x1b] = true) :
    Storage.Plain c i {caller := sender,self := addr} ⟨pc,[x],mem⟩ s 9
      ⟨pc+5,[Genesis.Endow.base tag,x],mem⟩ s := by
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b⟩,⟨d,e⟩,sh,_⟩ := h
  refine Storage.first (Storage.step_next (Proof.Steps.push1 a b)) (by simp) ?_
  refine Storage.first (Storage.step_next (Proof.Steps.push1 d e)) (by simp) ?_
  apply Storage.one
  · simp only [Storage.step,EVM.step,sh]; rfl
  · simp

theorem save {c rt data : Bytes} {pc n : Nat} {s : Storage.State} {i : Input}
    {fixed : List Binding} {fields : List FieldBinding} (sender addr : Nat)
    (ok : stores c rt.length n fixed fields pc = true) (full : data.length = 32*n) :
    let args := decode n data
    ∃ need, Storage.Path (c ++ data) i {caller := sender,self := addr}
      ⟨pc,[],rt ++ data⟩ s (pay sender args fixed fields s) need
      ⟨after fixed fields pc,[],rt ++ data⟩
      (apply sender args (fields.map (FieldBinding.resolve sender args) ++ fixed) s) ∧
      need ≤ pay sender args fixed fields s + 2301 := by
  induction fields generalizing pc s with
  | nil => exact Batch.save sender addr ok full
  | cons b bs ih =>
    simp only [stores,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨src,prior⟩,index⟩,owner⟩,ops⟩,tail⟩ := ok
    let who := b.owner.value sender (decode n data)
    let k := Genesis.Endow.key who b.key
    let x := b.amount sender (decode n data)
    have push := Source.push (sender := sender) (addr := addr) (s := s) (i := i) src full
    have value := Storage.join push (Credits.sum _ prior full)
    have shifted := Storage.join value (bank (site.append index data))
    have loaded := Storage.join shifted (Source.pushOn _ (by simp) owner full)
    have pair := site.append ops data
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at pair
    obtain ⟨add,op,_⟩ := pair
    have sum : Storage.Plain (c ++ data) i {caller := sender,self := addr}
        ⟨b.addPC pc,[who,Genesis.Endow.base b.key,x],rt ++ data⟩ s 3
        ⟨b.addPC pc+1,[k,x],rt ++ data⟩ s := by
      apply Storage.one
      · simp only [Storage.step,EVM.step,add]; rfl
      · simp
    have both := Storage.join loaded sum
    have put := store (s := s) (i := i) (e := {caller := sender,self := addr})
      (xs := []) (mem := rt ++ data) (k := k) (v := x) op rfl (by decide)
    change Storage.Path _ _ _ _ _ (price s {} k x) (max 2301 (price s {} k x)) _
      (s.store {} k x) at put
    obtain ⟨_,rest,lim⟩ := ih (s := s.store {} k x) tail
    simp only [List.map_cons,List.cons_append,FieldBinding.resolve,apply,after,pay] at *
    refine ⟨_, (both.trans put).trans rest, ?_⟩
    dsimp only [k,x,who] at *
    omega

end Schedule
end FormalEVM.IR.Auto.Batch
