import FormalEVM.Proof.LibraryPaths

namespace FormalEVM.Proof
open EVM

theorem InRange.checkedSubInputs {x y l h r s a b : Nat} {e f : DSL.Expr}
    (u : InRange x y e l h a) (v : InRange x y f r s b) :
    Correct (.sub e f) x y (flag (b > a)) ((a+modulus-b)%modulus) := by
  have word := u.word
  have fit : a-b < 2^256 := Nat.lt_of_le_of_lt (Nat.sub_le a b) u.word
  by_cases ok : b ≤ a
  · have eq : (a+modulus-b)%modulus = a-b := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp [Correct,DSL.Expr.output,DSL.Expr.eval,DSL.Ty.fits,u.meaning,v.meaning,ok,eq,
      flag,fit,Nat.not_lt.mpr ok]
  · simp [Correct,DSL.Expr.output,DSL.Expr.eval,u.meaning,v.meaning,ok,flag,Nat.lt_of_not_ge ok]

namespace LibraryABI
inductive Index where
  | mul (n : Nat)
  | shr (n : Nat)

def Index.mix (index : Index) (id : Nat) : Nat :=
  match index with
  | .mul n => n*id % modulus
  | .shr n => id >>> n

def tag (k : Index) (id : Nat) := 48 &&& k.mix id

theorem slots (k : Index) (id : Nat) :
    tag k id = 0 ∨ tag k id = 16 ∨ tag k id = 32 ∨ tag k id = 48 := by
  unfold tag
  have le : 48 &&& (k.mix id) ≤ 48 := Nat.and_le_left
  have eq : (48 &&& (k.mix id)) % 16 = 0 := by
    rw [show 16 = 2^4 from rfl,Nat.and_mod_two_pow,show 48 % 2^4 = 0 from rfl,Nat.zero_and]
  omega

def cost (k : Index) (a b c d : Nat) (i : Input) :=
  match tag k (read 4 i.data) with
  | 0 => a
  | 16 => b
  | 32 => c
  | _ => d

def slot (k : Index) (rs : List Row) (t : Nat) : Option Row :=
  rs.find? (fun r => tag k r.id == t)

def env (i : Input) := i.value ||| flag (i.data.length < 68)

def rejectFlag (i : Input) (id bad : Nat) := (env i ||| bad) ||| (id ^^^ read 4 i.data)

/-- Only a full selector match may return. The hash is allowed to collide
    with an arbitrary number of selectors outside the declared interface. -/
theorem fused {k : Index} {rs : List Row} {r : Row} {i : Input} {p : Input → Nat}
    {bad v : Nat}
    (complete : ∀ other ∈ rs, slot k rs (tag k other.id) = some other)
    (selected : slot k rs (tag k (read 4 i.data)) = some r)
    (identified : find rs r.id = some r)
    (out : r.method.output = .uint)
    (ok : Correct r.method.result (x i) (y i) bad v)
    (price : bad ≠ 0 → p i = r.failure) :
    invoice rs p p i =
      if rejectFlag i r.id bad = 0 then ⟨r.success,false,write 32 v⟩ else ⟨p i,true,[]⟩ := by
  have envZero : env i = 0 ↔ allowed i := test i
  simp only [rejectFlag,Nat.or_eq_zero_iff,xor_zero,envZero]
  by_cases allowedCall : allowed i
  · rw [invoice,ite_eq_left allowedCall]
    by_cases same : read 4 i.data = r.id
    · rw [same,identified]
      change charge r i = _
      rw [charge_correct out ok]
      by_cases h : bad = 0
      · simp [allowedCall,h]
      · simp [h,price h]
    · have none : find rs (read 4 i.data) = Option.none := by
        cases h : find rs (read 4 i.data) with
        | none => rfl
        | some other =>
          obtain ⟨mem,id⟩ := found h
          rw [id,complete other mem] at selected
          cases Option.some.inj selected
          contradiction
      rw [none,ite_eq_right (fun h => same h.2.symm)]
  · simp [invoice,allowedCall]

end LibraryABI
end FormalEVM.Proof
