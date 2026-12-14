import FormalEVM.Proof.LibraryFast

/-! Split a total method from the checked methods with a single computed
    JUMPI. The comparison consumes the full selector of the total method.
    The remaining slots still compare all four bytes before returning. -/
namespace FormalEVM.Proof.LibraryABI.Branch
open EVM

/-- A false comparison is the constant zero. This holds even for an
    arbitrary natural call value and arbitrarily long calldata. -/
def key (i : Input) : Nat :=
  (flag (i.value < flag (i.data.length > 67)) * read 4 i.data) % modulus

theorem key_eq (i : Input) :
    key i = if allowed i then read 4 i.data else 0 := by
  have fit : read 4 i.data < modulus :=
    Nat.lt_trans (read_lt _ _) (by decide)
  have gate : i.value < flag (i.data.length > 67) ↔ allowed i := by
    unfold flag allowed
    split <;> omega
  rw [key,flag]
  split
  next ok =>
    rw [ite_eq_left (gate.mp ok), Nat.one_mul, Nat.mod_eq_of_lt fit]
  next bad =>
    rw [ite_eq_right (fun ha => bad (gate.mpr ha)), Nat.zero_mul]
    rfl

def bucket (s : Nat) := tag (.shr 0) s

def choose (first : Row) (rest : List Row) (s : Nat) : Option Row :=
  if first.id = s then some first else slot (.shr 0) rest (bucket s)

variable {rows rest : List Row} {first r : Row} {i : Input}
         {invalid unknown : Input → Nat}

theorem getValid (nonzero : first.id ≠ 0) (hit : first.id ^^^ key i = 0) :
    allowed i ∧ read 4 i.data = first.id := by
  rw [xor_zero, key_eq] at hit
  split at hit
  next => exact ⟨by assumption,hit.symm⟩
  next => contradiction

theorem firstBill {v : Nat}
    (nonzero : first.id ≠ 0) (hit : first.id ^^^ key i = 0)
    (identified : find rows first.id = some first) (out : first.method.output = .uint)
    (ok : Correct first.method.result (x i) (y i) 0 v) :
    invoice rows invalid unknown i = ⟨first.success,false,write 32 v⟩ := by
  have valid := getValid nonzero hit
  rw [invoice,ite_eq_left valid.1,valid.2,identified]
  change charge first i = _
  rw [charge_correct out ok,ite_eq_left rfl]

theorem miss (complete : ∀ other ∈ rows, choose first rest other.id = some other)
    (direct : first.id ^^^ key i ≠ 0) (empty : slot (.shr 0) rest 0 = none)
    (h : bucket (key i) = 0) (same : allowed i → invalid i = unknown i) :
    invoice rows invalid unknown i = ⟨invalid i,true,[]⟩ := by
  by_cases ok : allowed i
  · have id : key i = read 4 i.data := by rw [key_eq,ite_eq_left ok]
    have none : find rows (read 4 i.data) = Option.none := by
      cases e : find rows (read 4 i.data) with
      | none => rfl
      | some other =>
        obtain ⟨mem,eq⟩ := found e
        have lookup := complete other mem
        rw [← eq, ← id, choose, ite_eq_right (mt (xor_zero _ _).mpr direct), h, empty] at lookup
        contradiction
    rw [invoice,ite_eq_left ok,none,same ok]
  · rw [invoice,ite_eq_right ok]

theorem checkedBill {bad v : Nat}
    (complete : ∀ other ∈ rows, choose first rest other.id = some other)
    (direct : first.id ^^^ key i ≠ 0) (nonzero : bucket (key i) ≠ 0)
    (selected : slot (.shr 0) rest (bucket (key i)) = some r)
    (identified : find rows r.id = some r) (out : r.method.output = .uint)
    (ok : Correct r.method.result (x i) (y i) bad v) (price : unknown i = r.failure) :
    invoice rows invalid unknown i =
      if (bad ||| (r.id ^^^ key i)) = 0 then ⟨r.success,false,write 32 v⟩
      else ⟨unknown i,true,[]⟩ := by
  have valid : allowed i := by
    apply Classical.byContradiction
    intro h
    rw [key_eq,ite_eq_right h] at nonzero
    exact nonzero rfl
  have id : key i = read 4 i.data := by rw [key_eq,ite_eq_left valid]
  rw [invoice,ite_eq_left valid]
  simp only [Nat.or_eq_zero_iff,xor_zero,id]
  by_cases same : r.id = read 4 i.data
  · rw [← same, identified]
    change charge r i = _
    rw [charge_correct out ok,price]
    simp
  · have none : find rows (read 4 i.data) = Option.none := by
      cases e : find rows (read 4 i.data) with
      | none => rfl
      | some other =>
        obtain ⟨mem,eq⟩ := found e
        have lookup := complete other mem
        rw [← eq, ← id, choose, ite_eq_right (mt (xor_zero _ _).mpr direct), selected] at lookup
        cases Option.some.inj lookup
        exact absurd eq.symm same
    rw [none,ite_eq_right (fun he => same he.2)]

/-- The rotated ADD sequence checks overflow against the other operand. -/
theorem add {m : DSL.Method} {peak : Nat}
    (h : Inline m [129,1,144,129,16] 15 peak) (i : Input) :
    Correct m.result (x i) (y i) (flag (x i > (x i+y i)%modulus)) ((x i+y i)%modulus) := by
  have b := Fast.add h i
  rw [Nat.add_comm (y i) (x i)] at b
  have u := xWord i
  have v := yWord i
  suffices (x i > (x i+y i)%modulus) ↔ (y i > (x i+y i)%modulus) by
    simp only [this]
    exact b
  by_cases lt : x i + y i < modulus
  · rw [Nat.mod_eq_of_lt lt]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

end FormalEVM.Proof.LibraryABI.Branch
