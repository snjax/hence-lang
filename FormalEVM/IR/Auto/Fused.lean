import FormalEVM.IR.Auto.Steps
import FormalEVM.IR.CompactDispatch

namespace FormalEVM.IR.Auto.Compact
open EVM Region StaticABI

/-- A selected method can include CALLVALUE in its existing rejection
    predicate. A shared check at the start avoids repeating these two bytes
    when the table grows. -/
def tailCheck (c : Bytes) (pc bad : Nat) (pay : Bool) :=
  if pay then sees c pc [.op 0x34,.op 0x17,.lit 1 bad,.op 0x57]
  else sees c pc [.lit 1 bad,.op 0x57]

def tailFee (pay : Bool) := if pay then 18 else 13
def afterTail (pc : Nat) (pay : Bool) := pc + if pay then 5 else 3

theorem tailPath {x : Nat} {c : Bytes} {pc bad : Nat} {i : Input} {pay : Bool} {xs : List Nat}
    (ok : tailCheck c pc bad pay = true) (reject : Region.reject c bad = true)
    (lim : xs.length ≤ 1022) :
    Path c i ⟨pc,x::xs,[]⟩ (tailFee pay)
      ⟨if x = 0 ∧ (pay = false ∨ i.value = 0) then afterTail pc pay else bad,xs,[]⟩ := by
  have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp reject).2
  cases pay <;> simp only [tailCheck,afterTail,tailFee,Bool.false_eq_true,Bool.true_eq_false,
    true_or,false_or,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  · obtain ⟨⟨d,u⟩,j,_⟩ := ok
    simp only [and_true]
    refine Path.first (Proof.Steps.push1 d u) (by simp; omega) ?_
    exact .cons (Proof.Steps.conditional j valid) (by simp; omega) (.refl _)
  obtain ⟨a,b,⟨d,u⟩,j,_⟩ := ok
  refine Path.first (g := 2) (b := ⟨pc+1,i.value::x::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,a]
  refine Path.first (g := 3) (b := ⟨pc+2,(i.value ||| x)::xs,[]⟩) ?_ (by simp; omega) ?_
  · simp only [step,b]
  refine Path.first (Proof.Steps.push1 d u) (by simp; omega) ?_
  refine Path.first (Proof.Steps.conditional j valid) (by simp; omega) ?_
  simp only [Nat.or_eq_zero_iff,and_comm]
  exact .refl _

/-- The last comparison consumes the selector. Its XOR is zero exactly
    on a match. Combine it with optional length and payment failures via OR.
    With a prior size guard, the bytes can encode a zero-ending tag too.
    [fusedPath] still requires the ordinary standalone check. -/
def fused (c : Bytes) (pc bad tag n target : Nat) (pay : Bool := false) (priorSize : Bool := false) :=
  sees c pc [.lit 4 tag,.op 0x18] &&
    if n = 4 then
      decide ((priorSize = true ∨ tag % 256 ≠ 0) ∧ target = afterTail (pc+6) pay) && tailCheck c (pc+6) bad pay
    else
      decide (target = afterTail (pc+11) pay) &&
        sees c (pc+6) [.lit 1 n,.op 0x36,.op 0x10,.op 0x17] &&
        tailCheck c (pc+11) bad pay

def fusedFee (n : Nat) (pay : Bool) := (if n = 4 then 6 else 17) + tailFee pay

theorem fusedWith {x : Nat} {c : Bytes} {pc bad tag n target : Nat} {i : Input} {pay priorSize : Bool}
    (ok : fused c pc bad tag n target pay priorSize = true) (reject : Region.reject c bad = true) :
    Path c i ⟨pc,[x],[]⟩ (fusedFee n pay)
      ⟨if (x = tag ∧ (n = 4 ∨ n ≤ i.data.length)) ∧ (pay = false ∨ i.value = 0)
       then target else bad,[],[]⟩ := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
  simp only [sees,Bool.and_eq_true,decide_eq_true_eq] at head
  obtain ⟨⟨a,v⟩,b,_⟩ := head
  have compare : Path c i ⟨pc,[x],[]⟩ 6 ⟨pc+6,[tag ^^^ x],[]⟩ := by
    refine Path.first (Proof.Steps.push4 a v) (by simp) ?_
    refine Path.first (g := 3) (b := ⟨pc+6,[tag ^^^ x],[]⟩) ?_ (by simp) (.refl _)
    simp only [step,b]
  unfold fusedFee
  by_cases zero : n = 4
  · simp only [zero,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at tail
    obtain ⟨⟨_,rfl⟩,j⟩ := tail
    have accept : tag ^^^ x = 0 ↔ x = tag ∧ (n = 4 ∨ n ≤ i.data.length) := by
      rw [Proof.xor_zero]
      simp [zero,eq_comm]
    rw [ite_eq_left zero]
    have p := compare.trans (tailPath j reject (by simp))
    simp only [accept] at p
    exact p
  simp only [zero,↓reduceIte,sees,Bool.and_eq_true,decide_eq_true_eq] at tail
  obtain ⟨⟨rfl,⟨d,w⟩,sz,lt,o,_⟩,j⟩ := tail
  let diff := tag ^^^ x
  let short := flag (i.data.length < n)
  have accept : short ||| diff = 0 ↔ x = tag ∧ (n = 4 ∨ n ≤ i.data.length) := by
    simp only [short,diff,Nat.or_eq_zero_iff,Proof.xor_zero,Proof.flag_zero,zero,false_or,
      Nat.not_lt,and_comm,eq_comm (a := tag)]
  rw [ite_eq_right zero]
  have h : Path c i ⟨pc,[x],[]⟩ 17 ⟨pc+11,[short ||| diff],[]⟩ := by
    refine compare.trans (extra := 11) ?_
    refine Path.first (Proof.Steps.push1 d w) (by simp) ?_
    refine Path.first (g := 2) (b := ⟨pc+9,[i.data.length,n,diff],[]⟩) ?_ (by simp) ?_
    · simp only [step,sz]; rfl
    refine Path.first (g := 3) (b := ⟨pc+10,[short,diff],[]⟩) ?_ (by simp) ?_
    · simp only [step,lt]; rfl
    refine Path.first (g := 3) (b := ⟨pc+11,[short ||| diff],[]⟩) ?_ (by simp) (.refl _)
    simp only [step,o]
  have p := h.trans (tailPath j reject (by simp))
  simp only [accept] at p
  exact p

theorem fusedPath {c : Bytes} {pc bad tag n target : Nat} {i : Input} {pay : Bool}
    (ok : fused c pc bad tag n target pay = true) (reject : Region.reject c bad = true)
    (free : pay = false → i.value = 0) :
    Path c i ⟨pc,[sig i],[]⟩ (fusedFee n pay)
      ⟨if sig i = tag ∧ allowed n i then target else bad,[],[]⟩ := by
  have h := fusedWith (x := sig i) (i := i) ok reject
  have accept : (sig i = tag ∧ (n = 4 ∨ n ≤ i.data.length)) ∧ (pay = false ∨ i.value = 0)
      ↔ sig i = tag ∧ allowed n i := by
    constructor
    · rintro ⟨⟨hit,rfl | long⟩,v⟩
      · simp only [fused,Bool.false_eq_true,false_or,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at ok
        exact ⟨hit,v.elim free id,Region.Compact.fullSelector (i := i) (by rw [hit]; exact ok.2.1.1)⟩
      · exact ⟨hit,v.elim free id,long⟩
    · exact fun e => ⟨⟨e.1,.inr e.2.2⟩,.inr e.2.1⟩
  simp only [accept] at h
  exact h

end FormalEVM.IR.Auto.Compact
