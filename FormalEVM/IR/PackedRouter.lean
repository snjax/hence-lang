import FormalEVM.IR.PackedHead

/-! Replay the relative table together with its complete selector checks.
Empty cells must jump straight to rejection. Every other cell holds a single
method whose virtual PC is six bytes into its guard. This keeps all existing
body offsets independent of the router. -/
namespace FormalEVM.IR.Packed
open EVM Region Bucket
set_option maxHeartbeats 210000

def members (p : Plan) (k : Nat) :=
  p.methods.filter fun m => decide (m.tag % divisor p = k)

def valid (c : Bytes) (p : Plan) (k : Nat) :=
  let dst := target c (divisor p) k
  let n := argSize p k
  decide (dst ∈ jumpdests c) &&
    match members p k with
    | [] => decide (dst = reject p ∧ n = 0)
    | [m] => decide (m.pc = dst + 6 ∧ m.tag % 256 ≠ 0 ∧ 4 ≤ n) &&
        Indexed.guard c dst m.tag n (reject p)
    | _ => false

def check (c : Bytes) (p : Plan) :=
  head c (divisor p) && (List.range (divisor p)).all (valid c p)

def price (p : Plan) (tag : Nat) :=
  let n := argSize p (tag % divisor p)
  if n = 0 then 47 else if (lookup Method.tag tag p.methods).isSome then 54
  else 47 + Indexed.price n

variable {c : Bytes} {p : Plan} {i : Input} {m : Method} {n : Nat}

private theorem exactCell (p : Plan) (i : Input) :
    lookup Method.tag (sig i) (members p (sig i % divisor p)) = select p i := by
  rw [members,lookup,List.find?_filter,select,lookup]
  congr 1
  funext m
  by_cases eq : sig i = m.tag <;> simp [eq]

private theorem reach (h : check c p = true) (i : Input) :
    Path c i ⟨0,[],[]⟩ 47 ⟨target c (divisor p) (sig i % divisor p),[sig i],[]⟩ ∧
    valid c p (sig i % divisor p) = true := by
  obtain ⟨pre,all⟩ := Bool.and_eq_true_iff.mp h
  have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1).1).1).1
  have cell := List.all_eq_true.mp all _ (List.mem_range.mpr (Nat.mod_lt (sig i) pos))
  exact ⟨arrive pre (of_decide_eq_true (Bool.and_eq_true_iff.mp cell).1),cell⟩

theorem known (h : check c p = true) (hit : select p i = some m) (eq : sig i = m.tag)
    (size : argSize p (m.tag % divisor p) = n) :
    4 ≤ i.data.length ∧
    Path c i ⟨0,[],[]⟩ (price p (sig i) + (if sig i % 256 = 0 then 22 else 0) + gateCost n)
      ⟨if allowed n i then body m.pc n else reject p,[],[]⟩ := by
  obtain ⟨a,b⟩ := reach h i
  have q := (exactCell p i).trans hit
  have sz : argSize p (sig i % divisor p) = n := by rw [eq]; exact size
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,sz] at b
  split at b
  · next xs => rw [xs] at q; simp [lookup] at q
  · next x xs =>
      have same : x = m := by
        rw [xs] at q
        exact (List.mem_singleton.mp (List.mem_of_find?_eq_some q)).symm
      subst x
      simp only [Bool.and_eq_true,decide_eq_true_eq] at b
      obtain ⟨_,⟨pc,nz,ge⟩,guard⟩ := b
      have nonzero : sig i % 256 ≠ 0 := by rw [eq]; exact nz
      have full := Compact.fullSelector (i := i) nonzero
      have path := a.trans (Indexed.checkGuard guard)
      have permit : Indexed.invalid i m.tag n = 0 ↔ allowed n i := by
        by_cases short : n = 4 <;> simp [Indexed.invalid,short,eq,allowed,full,Nat.or_eq_zero_iff,flag,and_comm]
      have fee : 47 + Indexed.price n = 54 + gateCost n := by
        unfold Indexed.price gateCost; split <;> rfl
      rw [fee] at path
      change lookup Method.tag (sig i) p.methods = _ at hit
      simp only [price,sz,hit,Option.isSome_some,nonzero,↓reduceIte,show n ≠ 0 from Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 4) ge),
        Nat.add_zero,pc,body]
      exact ⟨full,by simpa only [permit,Indexed.body] using path⟩
  · simp at b

theorem unknown (h : check c p = true) (miss : select p i = none) :
    ∃ s : List Nat, s.length ≤ 1022 ∧ Path c i ⟨0,[],[]⟩ (price p (sig i)) ⟨reject p,s,[]⟩ := by
  obtain ⟨a,b⟩ := reach h i
  have q := (exactCell p i).trans miss
  change lookup Method.tag (sig i) p.methods = _ at miss
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at b
  split at b
  · simp only [decide_eq_true_eq] at b
    obtain ⟨_,pc,sz⟩ := b
    rw [pc] at a
    exact ⟨[sig i],by simp,by simpa [price,sz] using a⟩
  · next x xs =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at b
      obtain ⟨_,⟨_,_,ge⟩,guard⟩ := b
      have bad : sig i ≠ x.tag := by
        intro eq
        rw [xs] at q
        simp [lookup,eq] at q
      have different : x.tag ^^^ sig i ≠ 0 := by
        intro eq
        apply bad
        have same := congrArg (fun t => x.tag ^^^ t) eq
        simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using same
      have wrong (n : Nat) : Indexed.invalid i x.tag n ≠ 0 := by
        unfold Indexed.invalid
        split <;> simp [Nat.or_eq_zero_iff,different]
      have nn : argSize p (sig i % divisor p) ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 4) ge)
      refine ⟨[],by decide,?_⟩
      simpa only [price,miss,Option.isSome_none,wrong,nn, Bool.false_eq_true,↓reduceIte] using a.trans (Indexed.checkGuard guard)
  · simp at b

end FormalEVM.IR.Packed
