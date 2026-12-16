import FormalEVM.IR.Auto.Batch.Source

/-! An earlier credit contributes only when its owner equals the current owner.
The compiler can drop terms ruled out by a successful guard. The generated
certificate must still establish the exact Nat equations for every owner. -/
namespace FormalEVM.IR.Auto.Batch.Credits
open EVM Region

abbrev Terms := List (Source × Source)

def after (owner : Source) : Terms → Nat → Nat
  | [], pc => pc
  | (who,v)::xs, pc => after owner xs (v.endPC (who.endPC (owner.endPC pc) + 1) + 2)

def pay (owner : Source) : Terms → Nat
  | [] => 0
  | (who,v)::xs => (owner.fee + who.fee + 3 + v.fee + 8) + pay owner xs

def value (sender : Nat) (args : List Nat) (owner : Source) : Terms → Nat → Nat
  | [], x => x
  | (who,v)::xs, x =>
    let equal := flag (who.value sender args = owner.value sender args)
    value sender args owner xs (((v.value sender args * equal) % modulus + x) % modulus)

def checked (c : Bytes) (offset arity : Nat) (owner : Source) : Terms → Nat → Bool
  | [], _ => true
  | (who,v)::xs, pc =>
    let eq := who.endPC (owner.endPC pc)
    let mul := v.endPC (eq+1)
    owner.checked c pc offset arity && who.checked c (owner.endPC pc) offset arity &&
    site c eq [.op 0x14] && v.checked c (eq+1) offset arity &&
    site c mul [.op 0x02,.op 0x01] && checked c offset arity owner xs (mul+2)

theorem sum {c rt data : Bytes} {pc n sender addr : Nat} {s : Storage.State} {i : Input}
    {owner : Source} {xs : Terms} (x : Nat)
    (ok : checked c rt.length n owner xs pc = true) (full : data.length = 32*n) :
    Storage.Plain (c ++ data) i {caller := sender,self := addr}
      ⟨pc,[x],rt ++ data⟩ s (pay owner xs)
      ⟨after owner xs pc,[value sender (decode n data) owner xs x],rt ++ data⟩ s := by
  induction xs generalizing pc x with
  | nil => exact .refl _ _
  | cons pair rest ih =>
    obtain ⟨who,v⟩ := pair
    simp only [checked,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨a,b⟩,eq⟩,p⟩,mul⟩,tail⟩ := ok
    have load := Source.pushOn (sender := sender) (addr := addr) (s := s) (i := i) [x] (by simp) a full
    have both := Storage.join load (Source.pushOn _ (by simp) b full)
    have test := site.append eq data
    have arith := site.append mul data
    simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at test arith
    let equal := flag (who.value sender (decode n data) = owner.value sender (decode n data))
    let product := (v.value sender (decode n data) * equal) % modulus
    let mulPC := v.endPC (who.endPC (owner.endPC pc) + 1)
    refine Storage.join ?_ (ih ((product + x) % modulus) tail)
    refine Storage.join (Storage.join (Storage.join both ?_) (Source.pushOn (s := s) [equal,x] (by simp) p full)) ?_
    · apply Storage.one
      · simp only [Storage.step,EVM.step,test.1]; rfl
      · simp
    · refine Storage.first (g := 5) (b := ⟨mulPC+1,[product,x],rt ++ data⟩) (t := s) ?_ (by simp) ?_
      · simp only [Storage.step,EVM.step,arith.1]; rfl
      · apply Storage.one
        · simp only [Storage.step,EVM.step,mulPC,arith.2.1]
        · simp

end FormalEVM.IR.Auto.Batch.Credits
