import FormalEVM.DSL.Semantics

namespace FormalEVM.DSL

private theorem extend (xs : List Nat) : ∃ ys : List Nat, ys.Nodup ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,h⟩ := ih
    by_cases mem : x ∈ ys
    · exact ⟨ys,nd,List.cons_subset.mpr ⟨mem,h⟩⟩
    · exact ⟨x :: ys, by simp [nd,mem], List.cons_subset.mpr
        ⟨by simp, fun _ hx => List.mem_cons_of_mem x (h hx)⟩⟩

theorem FieldTotal.unique {s : State} {field : String} {m n : Nat}
    (a : FieldTotal s field m) (b : FieldTotal s field n) : m = n := by
  obtain ⟨xs,_,hx⟩ := a
  obtain ⟨ys,_,hy⟩ := b
  obtain ⟨zs,nd,h⟩ := extend (xs ++ ys)
  exact (hx zs nd (fun _ e => h (List.mem_append_left _ e))).symm.trans
    (hy zs nd (fun _ e => h (List.mem_append_right _ e)))

private theorem sum_update {xs : List Nat} (nd : xs.Nodup) (a b : Nat → Nat)
    (owner : Nat) (h : ∀ i, owner ≠ i → b i = a i) :
    (xs.map b).sum + (if owner ∈ xs then a owner else 0) =
    (xs.map a).sum + (if owner ∈ xs then b owner else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    by_cases eq : owner = x
    · subst x
      simp [fresh] at ih
      simp [ih]; omega
    · simp [eq,h x eq]; omega

/-- Total after a single replacement is uniquely determined, including the
    case in which a previously empty account becomes nonzero. -/
theorem FieldTotal.update {a b : State} {f : String} {n owner : Nat}
    (pre : FieldTotal a f n)
    (off : ∀ i, owner ≠ i → b (.field f i) = a (.field f i)) :
    ∃ m, FieldTotal b f m ∧ m + a (.field f owner) = n + b (.field f owner) := by
  obtain ⟨xs,covers,h⟩ := pre
  let u := a (.field f owner)
  let v := b (.field f owner)
  have sum (ys : List Nat) (nd : ys.Nodup) (sub : owner :: xs ⊆ ys) :
      (ys.map (fun i => b (.field f i))).sum + u = n + v := by
    obtain ⟨mem,incl⟩ := List.cons_subset.mp sub
    have hs := sum_update nd (fun i => a (.field f i)) (fun i => b (.field f i)) owner off
    simpa [mem,h ys nd incl,u,v] using hs
  obtain ⟨zs,nd,sub⟩ := extend (owner :: xs)
  have hz := sum zs nd sub
  refine ⟨_,⟨owner :: xs,?_,?_⟩,hz⟩
  · intro i nonzero
    by_cases hi : owner = i
    · simp [hi]
    · rw [off i hi] at nonzero
      exact List.mem_cons_of_mem _ (covers i nonzero)
  · intro ys distinct incl
    exact Nat.add_right_cancel ((sum ys distinct incl).trans hz.symm)

theorem FieldTotal.zero (f : String) : FieldTotal empty f 0 := by
  refine ⟨[], by simp [empty], ?_⟩
  intro xs nd incl
  clear nd incl
  simp only [empty]
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem FieldTotal.bound {s : State} {f : String} {total : Nat} (h : FieldTotal s f total)
    (owner : Nat) : s (.field f owner) ≤ total := by
  let b : State := fun k => if k = .field f owner then 0 else s k
  obtain ⟨_,_,eq⟩ := FieldTotal.update (owner := owner) (b := b) h
    (by intro i hi; simp [b,Ne.symm hi])
  simp [b] at eq
  omega

def replace (s : State) (k : Key) (v : Nat) : State :=
  fun i => if k = i then v else s i

theorem FieldTotal.deploy (owner : Nat) (f : String) (n : Nat) :
    FieldTotal (replace empty (.field f owner) n) f n := by
  obtain ⟨t,ht,eq⟩ := FieldTotal.update (owner := owner)
    (b := replace empty (.field f owner) n) (FieldTotal.zero f)
    (by intro i hi; simp [replace,hi])
  simp [empty,replace] at eq
  exact eq ▸ ht

def credit (s : State) (k : Key) (n : Nat) : State :=
  replace s k (s k + n)

def move (s : State) (src dst : Key) (n : Nat) : State :=
  credit (replace s src (s src - n)) dst n

theorem transfer_equations {src dst : Key} {a b : State} {n : Nat} :
    Equations [.unknown src, .credit dst n] a b ↔
    ∃ v : Nat, b = credit (replace a src v) dst n := by
  constructor
  · intro h
    have hs := h src
    by_cases alias : dst = src
    · subst dst
      simp [equation, Equation.holds, Update.target] at hs
      obtain ⟨v,hv⟩ := hs
      refine ⟨v,funext fun k => ?_⟩
      by_cases eq : src = k
      · subst k
        simp [credit,replace,hv]
      · simp [credit,replace,eq]
        exact h.frame (by simp [Update.target,eq])
    · simp [equation, Equation.holds, Update.target, alias] at hs
      refine ⟨b src,funext fun k => ?_⟩
      by_cases eq : src = k
      · subst k
        simp [credit,replace,alias]
      by_cases recv : dst = k
      · subst k
        simpa [credit,replace,equation,Equation.holds,Update.target,eq] using h dst
      · simp [credit,replace,eq,recv]
        exact h.frame (by simp [Update.target,eq,recv])
  · rintro ⟨v,rfl⟩ k
    by_cases eq : src = k
    · subst k
      by_cases alias : dst = src <;>
        simp [equation,Equation.holds,Update.target,credit,replace,alias]
    · by_cases recv : dst = k
      · subst k
        simp [equation,Equation.holds,Update.target,credit,replace,eq]
      · simp [equation,Equation.holds,Update.target,credit,replace,eq,recv]

private theorem shift_total {a : State} {f : String} {total : Nat} (h : FieldTotal a f total)
    (src dst v n : Nat) :
    ∃ t, FieldTotal (credit (replace a (.field f src) v) (.field f dst) n) f t ∧
      t + a (.field f src) = total + v + n := by
  let mid := replace a (.field f src) v
  let out := credit mid (.field f dst) n
  obtain ⟨m,hmid,hm⟩ := FieldTotal.update (owner := src) (b := mid) h
    (by intro i hi; simp [mid,replace,hi])
  obtain ⟨t,hout,ht⟩ := FieldTotal.update (owner := dst) (b := out) hmid
    (by intro i hi; simp [out,credit,replace,hi])
  have atSrc : mid (.field f src) = v := by simp [mid,replace]
  have atDst : out (.field f dst) = mid (.field f dst) + n := by simp [out,credit,replace]
  refine ⟨t,hout,?_⟩
  omega

/-- The two declarative rules and conservation imply the exact transfer.
    Existence and uniqueness include transfers to oneself, even for amount zero. -/
theorem FieldTotal.transfer_iff {a b : State} {f : String} {total src dst n : Nat}
    (h : FieldTotal a f total) :
    (Equations [.unknown (.field f src), .credit (.field f dst) n] a b ∧
      FieldTotal b f total) ↔
    (n ≤ a (.field f src) ∧ b = move a (.field f src) (.field f dst) n) := by
  rw [transfer_equations]
  constructor
  · rintro ⟨⟨v,rfl⟩,post⟩
    obtain ⟨t,ht,eq⟩ := shift_total h src dst v n
    have unique := ht.unique post
    have value : v = a (.field f src) - n := by omega
    exact ⟨by omega, by rw [value]; rfl⟩
  · rintro ⟨fits,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    obtain ⟨t,ht,eq⟩ := shift_total h src dst (a (.field f src) - n) n
    have unique : t = total := by omega
    subst t
    exact ht

theorem move_self {a : State} {k : Key} {n : Nat} (fits : n ≤ a k) : move a k k n = a := by
  funext j
  by_cases eq : k = j
  · subst j; simp [move,credit,replace,Nat.sub_add_cancel fits]
  · simp [move,credit,replace,eq]

end FormalEVM.DSL
