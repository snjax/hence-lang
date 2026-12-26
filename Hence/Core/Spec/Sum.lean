import Hence.Core.Spec.Meaning

/-! Sums over all objects of some key types.

`Adds tys f n` speaks of any function, and `Total` of the entries of one table. Only finitely many values are not zero, so a sum over
all objects is one over any finite list of objects that has all of these. -/
namespace Hence.Core.Spec

/- ## Finite lists -/

def distinct {α} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ distinct as then distinct as else a :: distinct as

theorem mem_distinct {α} [DecidableEq α] {a : α} : ∀ {as : List α}, a ∈ distinct as ↔ a ∈ as
  | [] => by simp [distinct]
  | b :: as => by
    unfold distinct
    split
    · next h => rw [mem_distinct,List.mem_cons]; exact ⟨.inr,fun e => e.elim (fun e => e ▸ mem_distinct.mp h) id⟩
    · rw [List.mem_cons,List.mem_cons,mem_distinct]

theorem nodup_distinct {α} [DecidableEq α] : ∀ (as : List α), (distinct as).Nodup
  | [] => by simp [distinct]
  | b :: as => by
    unfold distinct
    split
    · exact nodup_distinct as
    · next h => exact List.nodup_cons.mpr ⟨h,nodup_distinct as⟩

theorem sum_filter (f : List Nat → Nat) : ∀ ks : List (List Nat), ((ks.filter (f · ≠ 0)).map f).sum = (ks.map f).sum
  | [] => rfl
  | k :: ks => by
    have := sum_filter f ks
    by_cases z : f k = 0 <;> simp_all

theorem sum_split (f : List Nat → Nat) (xs ks : List (List Nat)) (nd : xs.Nodup) (sub : xs ⊆ ks)
    (nk : ks.Nodup) : (ks.map f).sum = (xs.map f).sum + ((ks.filter (· ∉ xs)).map f).sum := by
  have perm : ks.Perm (xs ++ ks.filter (· ∉ xs)) := by
    refine (List.perm_ext_iff_of_nodup nk ?_).mpr fun a => ?_
    · refine List.nodup_append.mpr ⟨nd,nk.filter _,fun a ha b hb e => ?_⟩
      subst e
      simp only [List.mem_filter,decide_eq_true_eq] at hb
      exact hb.2 ha
    · simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
      constructor
      · intro h; by_cases m : a ∈ xs
        · exact .inl m
        · exact .inr ⟨h,m⟩
      · rintro (h | h)
        · exact sub h
        · exact h.1
  rw [(perm.map f).sum_nat,List.map_append,List.sum_append]

theorem sum_plus (f g : List Nat → Nat) : ∀ ks : List (List Nat), (ks.map fun k => f k + g k).sum = (ks.map f).sum + (ks.map g).sum
  | [] => rfl
  | k :: ks => by simp only [List.map_cons,List.sum_cons,sum_plus f g ks]; omega

theorem sum_times (c : Nat) (f : List Nat → Nat) : ∀ ks : List (List Nat), (ks.map fun k => c * f k).sum = c * (ks.map f).sum
  | [] => rfl
  | k :: ks => by simp only [List.map_cons,List.sum_cons,sum_times c f ks,Nat.mul_add]

theorem sum_le_each (f g : List Nat → Nat) : ∀ ks : List (List Nat), (∀ k ∈ ks, f k ≤ g k) → (ks.map f).sum ≤ (ks.map g).sum
  | [], _ => Nat.le_refl _
  | k :: ks, h => by
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h k List.mem_cons_self) (sum_le_each f g ks fun x m => h x (List.mem_cons_of_mem _ m))

theorem sum_none_each (f g : List Nat → Nat) : ∀ ks : List (List Nat), (∀ k ∈ ks, g k = 0 → f k = 0) → (ks.map g).sum = 0 →
    (ks.map f).sum = 0
  | [], _, _ => rfl
  | k :: ks, h, z => by
    simp only [List.map_cons,List.sum_cons] at z ⊢
    rw [h k List.mem_cons_self (by omega),sum_none_each f g ks (fun x m => h x (List.mem_cons_of_mem _ m)) (by omega)]

/- ## All objects -/

instance fitting : ∀ (tys : List Ty) (ks : List Nat), Decidable (keysFit tys ks)
  | [], [] => .isTrue trivial
  | t :: ts, k :: ks => have := fitting ts ks; inferInstanceAs (Decidable (t.has k = true ∧ keysFit ts ks))
  | [], _ :: _ | _ :: _, [] => .isFalse id

theorem keysFit_nil : keysFit [] [] := trivial

theorem keysFit_cons {t : Ty} {tys : List Ty} {k : Nat} {ks : List Nat} (here : t.has k = true) (rest : keysFit tys ks) :
    keysFit (t :: tys) (k :: ks) := ⟨here,rest⟩

theorem has_below {t : Ty} {b k : Nat} (bound : t.bound = some b) (h : k < b) : t.has k = true := by
  simp [Ty.has,bound,h]

theorem objects_nil (tys : List Ty) : ∀ k ∈ ([] : List (List Nat)), keysFit tys k := by simp

theorem objects_cons {tys : List Ty} {k : List Nat} {ks : List (List Nat)} (here : keysFit tys k)
    (rest : ∀ k ∈ ks, keysFit tys k) : ∀ x ∈ k :: ks, keysFit tys x := List.forall_mem_cons.mpr ⟨here,rest⟩

/-- How many objects these types have, if their keys are limited. -/
def howMany : List Ty → Option Nat
  | [] => some 1
  | t :: ts => match t.bound, howMany ts with
    | some b, some n => some (b * n)
    | _, _ => none

/-- All objects of these types, if there are at most eight, as with an enum or a bool as the key. -/
def objectsOf : List Ty → List (List Nat)
  | [] => [[]]
  | t :: ts => (List.range (t.bound.getD 0)).flatMap fun k => (objectsOf ts).map (k :: ·)

def few (tys : List Ty) : List (List Nat) := if (howMany tys).any (· ≤ 8) then objectsOf tys else []

theorem objectsOf_length : ∀ {tys : List Ty} {n : Nat}, howMany tys = some n → (objectsOf tys).length = n
  | [], n, h => by simpa [howMany,objectsOf] using h
  | t :: ts, n, h => by
    cases b : t.bound <;> cases c : howMany ts <;> simp [howMany,b,c] at h
    subst h
    simp [objectsOf,b,List.length_flatMap,objectsOf_length c,List.map_const']

theorem mem_objectsOf : ∀ {tys : List Ty} {n : Nat}, howMany tys = some n → ∀ {k}, keysFit tys k → k ∈ objectsOf tys
  | [], _, _, [], _ => by simp [objectsOf]
  | t :: ts, n, h, k :: ks, fit => by
    cases b : t.bound <;> cases c : howMany ts <;> simp [howMany,b,c] at h
    have here := fit.1
    simp only [Ty.has,b,Option.all_some,decide_eq_true_eq] at here
    simp only [objectsOf,b,Option.getD_some,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨k,here,ks,mem_objectsOf c fit.2,rfl⟩

/-- As many different objects as there are at all are all of them. -/
theorem all_objects {tys : List Ty} {xs : List (List Nat)} (many : howMany tys = some xs.length) (nd : xs.Nodup)
    (real : ∀ k ∈ xs, keysFit tys k) (k : List Nat) (fit : keysFit tys k) : k ∈ xs := by
  refine Decidable.byContradiction fun out => ?_
  have := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset (l₂ := objectsOf tys)
    (List.forall_mem_cons.mpr ⟨mem_objectsOf many fit,fun x m => mem_objectsOf many (real x m)⟩)
  rw [objectsOf_length many,List.length_cons] at this
  omega

/-- `n` is the sum of the table over all objects of these types. -/
def Total (s : State) (table : String) (tys : List Ty) (n : Nat) : Prop := Adds tys (s table) n

namespace Adds
variable {tys : List Ty} {f g : List Nat → Nat} {n m : Nat}

/-- Any list of objects that has all values other than zero gives the sum. -/
theorem of (ks : List (List Nat)) (nd : ks.Nodup) (real : ∀ k ∈ ks, keysFit tys k) (cover : ∀ k, keysFit tys k → f k ≠ 0 → k ∈ ks) :
    Adds tys f (ks.map f).sum :=
  ⟨ks.filter (f · ≠ 0),nd.filter _,fun k => by
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨real k h.1,h.2⟩,fun h => ⟨cover k h.1 h.2,h.2⟩⟩,sum_filter f ks⟩

theorem unique (a : Adds tys f n) (b : Adds tys f m) : n = m := by
  obtain ⟨u,nu,hu,rfl⟩ := a
  obtain ⟨v,nv,hv,rfl⟩ := b
  exact (((List.perm_ext_iff_of_nodup nu nv).mpr fun k => (hu k).trans (hv k).symm).map f).sum_nat

/-- Values at keys of no object do not matter. -/
theorem congr (a : Adds tys f n) (same : ∀ k, keysFit tys k → g k = f k) : Adds tys g n := by
  obtain ⟨u,nd,hu,rfl⟩ := a
  refine ⟨u,nd,fun k => (hu k).trans (and_congr_right fun o => by rw [same k o]),congrArg _ (List.map_congr_left fun k m => ?_)⟩
  exact same k ((hu k).mp m).1

/-- Two sums over one list of objects, which also has those of `xs`. -/
theorem common (a : Adds tys f n) (b : Adds tys g m) (xs : List (List Nat)) (real : ∀ k ∈ xs, keysFit tys k) :
    ∃ ks : List (List Nat), ks.Nodup ∧ xs ⊆ ks ∧ (∀ k ∈ ks, keysFit tys k) ∧
      (∀ k, keysFit tys k → f k ≠ 0 ∨ g k ≠ 0 → k ∈ ks) ∧ (ks.map f).sum = n ∧ (ks.map g).sum = m := by
  have ⟨u,_,hu,_⟩ := a
  have ⟨v,_,hv,_⟩ := b
  have mem (k) : k ∈ distinct (u ++ v ++ xs) ↔ k ∈ u ∨ k ∈ v ∨ k ∈ xs := by simp [mem_distinct]
  have all (k) (h : k ∈ distinct (u ++ v ++ xs)) : keysFit tys k :=
    ((mem k).mp h).elim (fun h => ((hu k).mp h).1) (·.elim (fun h => ((hv k).mp h).1) (real k))
  have cover (k) (o : keysFit tys k) (nz : f k ≠ 0 ∨ g k ≠ 0) : k ∈ distinct (u ++ v ++ xs) :=
    (mem k).mpr (nz.elim (fun h => .inl ((hu k).mpr ⟨o,h⟩)) fun h => .inr (.inl ((hv k).mpr ⟨o,h⟩)))
  have nd := nodup_distinct (u ++ v ++ xs)
  exact ⟨_,nd,fun k h => (mem k).mpr (.inr (.inr h)),all,cover,(of _ nd all fun k o h => cover k o (.inl h)).unique a,
    (of _ nd all fun k o h => cover k o (.inr h)).unique b⟩

/-- Both sums over one list of objects, those of `xs` apart from the others. -/
theorem split (a : Adds tys f n) (b : Adds tys g m) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) :
    ∃ ks : List (List Nat), (∀ k ∈ ks, keysFit tys k ∧ k ∉ xs) ∧ n = (xs.map f).sum + (ks.map f).sum ∧
      m = (xs.map g).sum + (ks.map g).sum := by
  obtain ⟨ks,nk,sub,all,_,rfl,rfl⟩ := a.common b xs real
  exact ⟨ks.filter (· ∉ xs),fun k h => ⟨all k (List.mem_filter.mp h).1,by simpa using (List.mem_filter.mp h).2⟩,
    sum_split _ xs ks nd sub nk,sum_split _ xs ks nd sub nk⟩

theorem le (h : Adds tys f n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) : (xs.map f).sum ≤ n := by
  obtain ⟨ks,_,rfl,_⟩ := h.split h xs nd real
  exact Nat.le_add_right _ _

/-- A sum with few objects is the sum of all their entries. -/
theorem whole (h : Adds tys f n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (many : howMany tys = some xs.length) : (xs.map f).sum = n :=
  (of xs nd real fun k fit _ => all_objects many nd real k fit).unique h

/-- Two sums differ by the places where the functions differ. -/
theorem diff (a : Adds tys f n) (b : Adds tys g m) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (same : ∀ k, keysFit tys k → k ∉ xs → g k = f k) : n + (xs.map g).sum = m + (xs.map f).sum := by
  obtain ⟨ks,others,rfl,rfl⟩ := a.split b xs nd real
  rw [List.map_congr_left fun k m => same k (others k m).1 (others k m).2]
  omega

/-- The new sum, given the change at the touched places. -/
theorem move (a : Adds tys f n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (same : ∀ k, keysFit tys k → k ∉ xs → g k = f k) (eq : n + (xs.map g).sum = m + (xs.map f).sum) : Adds tys g m := by
  obtain ⟨ks,nk,sub,all,cover,e,_⟩ := a.common a xs real
  have b : Adds tys g (ks.map g).sum := .of ks nk all fun k o nz => by
    by_cases mem : k ∈ xs
    · exact sub mem
    · exact cover k o (.inl (by rwa [← same k o mem]))
  have := a.diff b xs nd real same
  rwa [show m = (ks.map g).sum by omega]

theorem zero (tys : List Ty) : Adds tys (fun _ => 0) 0 := ⟨[],List.nodup_nil,by simp,rfl⟩

theorem plus (a : Adds tys f n) (b : Adds tys g m) : Adds tys (fun k => f k + g k) (n+m) := by
  obtain ⟨ks,nd,_,all,cover,rfl,rfl⟩ := a.common b [] (by simp)
  rw [← sum_plus]
  exact of ks nd all fun k o nz => cover k o (by omega)

theorem times (c : Nat) (a : Adds tys f n) : Adds tys (fun k => c * f k) (c*n) := by
  obtain ⟨u,nd,hu,rfl⟩ := a
  rw [← sum_times]
  exact of u nd (fun k m => ((hu k).mp m).1) fun k o nz => (hu k).mpr ⟨o,fun z => nz (by simp [z])⟩

/-- The factor stands where the rule has it, since linear arithmetic does not know that `c * x` is `x * c`. -/
theorem times' (c : Nat) (a : Adds tys f n) : Adds tys (fun k => f k * c) (n*c) := by
  simpa only [Nat.mul_comm] using a.times c

/-- If each value of the first is at most that of the second, the same holds for what lies outside of the places `xs`. -/
theorem pair (a : Adds tys f n) (b : Adds tys g m) (each : ∀ ks, keysFit tys ks → f ks ≤ g ks) (xs : List (List Nat))
    (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) : n + (xs.map g).sum ≤ m + (xs.map f).sum := by
  obtain ⟨ks,others,rfl,rfl⟩ := a.split b xs nd real
  have := sum_le_each f g ks fun k h => each k (others k h).1
  omega

/-- If the first has values only where the second has some, nothing of it lies outside of the places `xs` unless there is
something of the second. -/
theorem none (a : Adds tys f n) (b : Adds tys g m) (each : ∀ ks, keysFit tys ks → g ks = 0 → f ks = 0) (xs : List (List Nat))
    (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) : n = (xs.map f).sum ∨ (xs.map g).sum < m := by
  obtain ⟨ks,others,rfl,rfl⟩ := a.split b xs nd real
  by_cases z : (ks.map g).sum = 0
  · exact .inl (by rw [sum_none_each f g ks (fun k h => each k (others k h).1) z,Nat.add_zero])
  · exact .inr (by omega)

end Adds

namespace Total
variable {s t : State} {T : String} {tys : List Ty} {n m : Nat}

theorem adds (h : Total s T tys n) : Adds tys (s T) n := h

theorem le (h : Total s T tys n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) : (xs.map (s T)).sum ≤ n :=
  h.adds.le xs nd real

theorem whole (h : Total s T tys n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (many : howMany tys = some xs.length) : (xs.map (s T)).sum = n := h.adds.whole xs nd real many

theorem diff (a : Total s T tys n) (b : Total t T tys m) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (same : ∀ k, k ∉ xs → t T k = s T k) : n + (xs.map (t T)).sum = m + (xs.map (s T)).sum := a.adds.diff b.adds xs nd real fun k _ => same k

theorem move (a : Total s T tys n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (same : ∀ k, k ∉ xs → t T k = s T k) (eq : n + (xs.map (t T)).sum = m + (xs.map (s T)).sum) : Total t T tys m :=
  a.adds.move xs nd real (fun k _ => same k) eq

theorem empty (T : String) (tys : List Ty) : Total State.empty T tys 0 := Adds.zero tys

end Total

/- ## Rules -/

theorem keysFit_length : ∀ {tys : List Ty} {ks : List Nat}, keysFit tys ks → ks.length = tys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (keysFit_length h.2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem vars_eval (s : State) (c : Ctx) (ks : List Nat) : evalAll s c ks (vars ks.length) = some ks := by
  have go : ∀ (ks env : List Nat), evalAll s c (env ++ ks) ((List.range' env.length ks.length).map .var) = some ks := by
    intro ks
    induction ks with
    | nil => intro env; rfl
    | cons k ks ih =>
      intro env
      have := ih (env ++ [k])
      rw [List.append_assoc,List.length_append] at this
      simp only [List.length_cons,List.range'_succ,List.map_cons,evalAll,Expr.eval,List.singleton_append,List.length_nil] at this ⊢
      simp [this]
  simpa [vars,List.range_eq_range'] using go ks []

/-- A sum holds in another state, if summand and total have the same values there. -/
theorem Rule.sum_same {s t : State} {outer tys : List Ty} {part part' total total' : Expr}
    (parts : ∀ env, part.eval s nobody env = part'.eval t nobody env) (totals : ∀ env, total.eval s nobody env = total'.eval t nobody env)
    (h : (sum outer tys part total).Holds s) : (sum outer tys part' total').Holds t := fun ks fit =>
  have ⟨f,n,e,each,a⟩ := h ks fit
  ⟨f,n,(totals ks).symm.trans e,fun k fit => (parts (ks ++ k)).symm.trans (each k fit),a⟩

/-- What the sum over a whole table says. -/
theorem Rule.whole_holds {s : State} {T : String} {tys : List Ty} {total : Expr} :
    (whole T tys total).Holds s ↔ ∃ n, total.eval s nobody [] = some n ∧ Total s T tys n := by
  have read (k) (fit : keysFit tys k) : (Expr.read T (vars tys.length)).eval s nobody ([] ++ k) = some (s T k) := by
    rw [Expr.eval,List.nil_append,← keysFit_length fit,vars_eval]; rfl
  constructor
  · intro h
    obtain ⟨f,n,e,each,a⟩ := h [] trivial
    exact ⟨n,e,a.congr fun k fit => Option.some.inj ((read k fit).symm.trans (each k fit))⟩
  · rintro ⟨n,e,a⟩ ks fit
    cases ks with
    | nil => exact ⟨s T,n,e,read,a⟩
    | cons => exact fit.elim

/- ## Sums over a part of the records

The outer keys of a rule are those of its `each`. At given outer keys only a few records matter to a method, and `adds` adds up
their summands. All others stay as they were. -/

/-- What the rule says at the outer keys `ks`. -/
def SumAt (tys : List Ty) (part total : Expr) (s : State) (ks : List Nat) : Prop :=
  ∃ f n, total.eval s nobody ks = some n ∧ (∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some (f k)) ∧ Adds tys f n

/-- The summands at the places `xs`, added up. -/
def Expr.adds (e : Expr) (s : State) (ks : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | x :: xs => do return (← e.eval s nobody (ks ++ x)) + (← e.adds s ks xs)

/-- Outside of the places `xs` each summand is what it was. -/
def Expr.Still (e : Expr) (tys : List Ty) (s t : State) (ks : List Nat) (xs : List (List Nat)) : Prop :=
  ∀ k, keysFit tys k → k ∉ xs → e.eval t nobody (ks ++ k) = e.eval s nobody (ks ++ k)

section
variable {outer tys : List Ty} {part total total' : Expr} {s t : State} {ks : List Nat} {n : Nat}

theorem adds_map {f : List Nat → Nat} (each : ∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some (f k)) :
    ∀ xs : List (List Nat), (∀ k ∈ xs, keysFit tys k) → part.adds s ks xs = some (xs.map f).sum
  | [], _ => rfl
  | x :: xs, real => by
    rw [Expr.adds,each x (real x List.mem_cons_self),adds_map each xs fun k m => real k (List.mem_cons_of_mem _ m)]
    rfl

theorem adds_some : ∀ {xs : List (List Nat)} {n : Nat}, part.adds s ks xs = some n →
    ∀ k ∈ xs, ∃ v, part.eval s nobody (ks ++ k) = some v
  | [], _, _, k, m => by cases m
  | x :: xs, n, h, k, m => by
    rw [Expr.adds] at h
    cases a : part.eval s nobody (ks ++ x) with
    | none => simp [a] at h
    | some v =>
      cases b : part.adds s ks xs with
      | none => simp [a,b] at h
      | some w =>
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨v,a⟩
        · exact adds_some b k m

theorem sum_at (h : (Rule.sum outer tys part total).Holds s) (ks : List Nat) (fit : keysFit outer ks) : SumAt tys part total s ks :=
  h ks fit

/-- What the sums before and after a change say about the places `xs`. -/
theorem part_moves (old : SumAt tys part total s ks) (new : SumAt tys part total' t ks) (xs : List (List Nat)) (nd : xs.Nodup)
    (real : ∀ k ∈ xs, keysFit tys k) (still : part.Still tys s t ks xs) :
    ∃ n m a b, total.eval s nobody ks = some n ∧ total'.eval t nobody ks = some m ∧ part.adds s ks xs = some a ∧
      part.adds t ks xs = some b ∧ n + b = m + a ∧ a ≤ n ∧ b ≤ m := by
  obtain ⟨f,n,hn,ef,a⟩ := old
  obtain ⟨g,m,hm,eg,b⟩ := new
  exact ⟨n,m,_,_,hn,hm,adds_map ef xs real,adds_map eg xs real,
    a.diff b xs nd real fun k o no => Option.some.inj ((eg k o).symm.trans ((still k o no).trans (ef k o))),a.le xs nd real,b.le xs nd real⟩

/-- What a sum says about some places in one state. -/
theorem part_at (h : SumAt tys part total s ks) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) :
    ∃ n a, total.eval s nobody ks = some n ∧ part.adds s ks xs = some a ∧ a ≤ n := by
  obtain ⟨f,n,hn,ef,a⟩ := h
  exact ⟨n,_,hn,adds_map ef xs real,a.le xs nd real⟩

/-- A sum of which nothing counts. -/
theorem part_zero (h : SumAt tys part total s ks) (zero : ∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some 0) :
    total.eval s nobody ks = some 0 := by
  obtain ⟨f,n,hn,ef,a⟩ := h
  rw [hn,a.unique ((Adds.zero tys).congr fun k o => Option.some.inj ((ef k o).symm.trans (zero k o)))]

/-- A sum over records that nobody has written to is zero, whatever the rule says of the total. -/
theorem sum_blank (zero : ∀ ks, keysFit outer ks → ∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some 0) :
    (Rule.sum outer tys part (.lit 0)).Holds s := fun ks fit => ⟨_,0,rfl,zero ks fit,.zero tys⟩

/-- A sum stays right if both sides change by the same amount. -/
theorem part_kept (old : SumAt tys part total s ks) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (still : part.Still tys s t ks xs)
    (h : ∀ n x, total.eval s nobody ks = some n → part.adds s ks xs = some x → x ≤ n →
      ∃ m y, total'.eval t nobody ks = some m ∧ part.adds t ks xs = some y ∧ n + y = m + x) : SumAt tys part total' t ks := by
  obtain ⟨f,n,hn,each,a⟩ := old
  obtain ⟨m,y,hm,hy,eq⟩ := h n _ hn (adds_map each xs real) (a.le xs nd real)
  have eg (k) (o : keysFit tys k) : part.eval t nobody (ks ++ k) = some ((part.eval t nobody (ks ++ k)).getD 0) := by
    by_cases mem : k ∈ xs
    · obtain ⟨v,e⟩ := adds_some hy k mem; rw [e]; rfl
    · rw [still k o mem,each k o]; rfl
  refine ⟨_,m,hm,eg,a.move xs nd real (fun k o no => ?_) ?_⟩
  · show (part.eval t nobody (ks ++ k)).getD 0 = f k
    rw [still k o no,each k o]; rfl
  · rw [Option.some.inj ((adds_map eg xs real).symm.trans hy)]; exact eq
/-- The first two facts for numbers that are computed already. -/
theorem part_le (h : SumAt tys part total s ks) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) {n a : Nat}
    (hn : total.eval s nobody ks = some n) (ha : part.adds s ks xs = some a) : a ≤ n := by
  obtain ⟨n',a',hn',ha',le⟩ := part_at h xs nd real
  rw [hn] at hn'; rw [ha] at ha'; cases hn'; cases ha'; exact le

theorem part_change (old : SumAt tys part total s ks) (new : SumAt tys part total' t ks) (xs : List (List Nat)) (nd : xs.Nodup)
    (real : ∀ k ∈ xs, keysFit tys k) (still : part.Still tys s t ks xs) {n m a b : Nat} (hn : total.eval s nobody ks = some n)
    (hm : total'.eval t nobody ks = some m) (ha : part.adds s ks xs = some a) (hb : part.adds t ks xs = some b) : n + b = m + a := by
  obtain ⟨n',m',a',b',hn',hm',ha',hb',eq,_⟩ := part_moves old new xs nd real still
  rw [hn] at hn'; rw [hm] at hm'; rw [ha] at ha'; rw [hb] at hb'; cases hn'; cases hm'; cases ha'; cases hb'; exact eq

theorem part_keeps (old : SumAt tys part total s ks) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k)
    (still : part.Still tys s t ks xs) {n m a b : Nat} (hn : total.eval s nobody ks = some n) (hm : total'.eval t nobody ks = some m)
    (ha : part.adds s ks xs = some a) (hb : part.adds t ks xs = some b) (h : a ≤ n → n + b = m + a) : SumAt tys part total' t ks :=
  part_kept old xs nd real still fun n' a' hn' ha' le => by
    rw [hn] at hn'; rw [ha] at ha'; cases hn'; cases ha'; exact ⟨m,b,hm,hb,h le⟩

theorem part_void (h : SumAt tys part total s ks) (zero : ∀ k, keysFit tys k → part.eval s nobody (ks ++ k) = some 0) {n : Nat}
    (hn : total.eval s nobody ks = some n) : n = 0 := Option.some.inj (hn.symm.trans (part_zero h zero))

end

/- ## The ether of a contract -/

section
variable {p : Spec} {s t : State} {n : Nat} {line : Nat} {tys : List Ty} {part : Expr}

/-- That the ether covers an amount is a rule like any other, with a number for the ether. So the amount can have a value
only by the other invariants, as `assets - lent`. -/
theorem Backs.value {e : Expr} (owes : p.owes = some ⟨line,.value e⟩) :
    p.Backs s n ↔ (Rule.holds (.op .le e (.lit n))).Holds s := by
  have both (v : Option Nat) : (∃ m, v = some m ∧ m ≤ n) ↔ (do Op.apply .le (← v) (← some n)) = some 1 := by
    cases v with
    | none => exact ⟨fun ⟨_,h,_⟩ => (nomatch h),fun h => (nomatch h)⟩
    | some m =>
      refine ⟨fun ⟨_,h,le⟩ => by cases h; exact congrArg some (ite_eq_left le),fun h => ⟨m,rfl,Classical.byContradiction fun le => ?_⟩⟩
      exact absurd ((ite_eq_right le).symm.trans (Option.some.inj h)) Nat.zero_ne_one
  exact ⟨fun h => (both _).mp (h _ owes),fun h o some_ => by rw [owes] at some_; cases some_; exact (both _).mpr h⟩

/-- The sum is a number `m`, of which the source says no more than that the ether covers it. -/
theorem Backs.sum (h : p.Backs s n) (owes : p.owes = some ⟨line,.sum tys part⟩) : ∃ m, SumAt tys part (.lit m) s [] ∧ m ≤ n := by
  obtain ⟨f,m,each,a,le⟩ := h _ owes
  exact ⟨m,⟨f,m,rfl,each,a⟩,le⟩

/-- Only the records in `xs` change, and the ether covers what their summands gain. -/
theorem Backs.of_sum (owes : p.owes = some ⟨line,.sum tys part⟩) {m a b : Nat} (old : SumAt tys part (.lit m) s [])
    (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) (still : part.Still tys s t [] xs)
    (ha : part.adds s [] xs = some a) (hb : part.adds t [] xs = some b) (h : a ≤ m → m + b ≤ n + a) : p.Backs t n :=
  fun o some_ => by
    rw [owes] at some_; cases some_
    have le := part_le old xs nd real rfl ha
    obtain ⟨f,k,e,each,adds⟩ := part_keeps (total' := .lit (m + b - a)) old xs nd real still rfl rfl ha hb fun _ => by omega
    cases e
    exact ⟨f,_,each,adds,by have := h le; omega⟩

end

end Hence.Core.Spec
