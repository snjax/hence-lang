import FixedToken
import token.Invariants

namespace Fixed.Certificate
open Protocol FixedToken
set_option maxHeartbeats 2000000

def read (b : Book) : Key → Nat
  | .balance a => bal b a.owner
  | .limit o s => allow b o.owner s.owner

def context (e : Env) (b : Book) : Context Key := ⟨read b,e.caller,e.static⟩

variable {u : List Nat} {b c : Book} {s d n t : Nat}

theorem invariant_eq : invariantHolds u (read b) ↔ mass u b = ERC20.supply := by rfl

def addAt (i j v : Nat) := if i = j then v else 0

theorem sumAt (nd : u.Nodup) (s n : Nat) :
    (u.map fun i => addAt i s n).sum = if s ∈ u then n else 0 := by
  induction u with
  | nil => simp
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih hu]
    by_cases eq : i = s
    · subst i; simp [addAt,hi]
    · simp [addAt,eq,Ne.symm eq]

theorem sumAdd (u : List Nat) (f g : Nat → Nat) :
    (u.map fun i => f i + g i).sum = (u.map f).sum + (u.map g).sum := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.map_cons,List.sum_cons,ih]; omega

-- No guard and no sender debit in this premise. The unknown Nat base is
-- constrained by conservation alone. The recipient may be the sender.
def Implicit (b c : Book) (s d n : Nat) :=
  ∀ i, if i = s then ∃ r : Nat, bal c i = r + addAt i d n
       else bal c i = bal b i + addAt i d n

def Flow (b c : Book) (s d n : Nat) :=
  n ≤ bal b s ∧ ∀ i, bal c i + addAt i s n = bal b i + addAt i d n

theorem solve (nd : u.Nodup) (hs : s ∈ u) (hd : d ∈ u)
    (massEq : mass u c = mass u b) : Implicit b c s d n ↔ Flow b c s d n := by
  constructor
  · intro step
    obtain ⟨r,hr⟩ := (ite_eq_left rfl).mp (step s)
    have point : (fun i => bal c i + addAt i s (bal b s)) =
        fun i => (bal b i + addAt i d n) + addAt i s r := by
      funext i
      by_cases eq : i = s
      · subst i; rw [hr]; simp only [addAt,ite_true]; omega
      · have h := (ite_eq_right eq).mp (step i)
        simp [h,addAt,eq]
    have totals := congrArg (fun f : Nat → Nat => (u.map f).sum) point
    change (u.map fun i => bal c i + addAt i s (bal b s)).sum =
      (u.map fun i => (bal b i + addAt i d n) + addAt i s r).sum at totals
    rw [sumAdd u (bal c) (fun i => addAt i s (bal b s)),
        sumAdd u (fun i => bal b i + addAt i d n) (fun i => addAt i s r),
        sumAdd u (bal b) (fun i => addAt i d n),
        sumAt nd, sumAt nd, sumAt nd, ite_eq_left hs, ite_eq_left hd, ite_eq_left hs] at totals
    unfold mass at massEq
    have residual : bal b s = r + n := by omega
    refine ⟨by omega, fun i => ?_⟩
    by_cases eq : i = s
    · subst i; rw [hr,residual]; simp only [addAt,ite_true]; omega
    · simpa [addAt,eq] using (ite_eq_right eq).mp (step i)
  · rintro ⟨hn,h⟩ i
    specialize h i
    split
    · rename_i eq; subst i
      refine ⟨bal b s - n,?_⟩
      simp only [addAt,ite_true] at h ⊢
      omega
    · rename_i ne; simpa [addAt,ne] using h

def movementRules (s d n : Nat) : List (Change Key) :=
  [.unknown (.balance ⟨s⟩), .credit (.balance ⟨d⟩) n]

theorem components (xs : List (Change Key)) :
    Equations xs (read b) (read c) ↔
    (∀ i, (equation (.balance ⟨i⟩) xs).holds (bal b i) (bal c i)) ∧
    (∀ i j, (equation (.limit ⟨i⟩ ⟨j⟩) xs).holds (allow b i j) (allow c i j)) := by
  constructor
  · intro h; exact ⟨fun i => h (.balance ⟨i⟩), fun i j => h (.limit ⟨i⟩ ⟨j⟩)⟩
  · rintro ⟨f,g⟩ (⟨⟨i⟩⟩|⟨⟨i⟩,⟨j⟩⟩)
    · exact f i
    · exact g i j

def Unspent (b c : Book) := ∀ i j, allow c i j = allow b i j
def Spent (b c : Book) (s t n : Nat) :=
  ∀ i j, if i = s ∧ j = t then n ≤ allow b i j ∧ allow c i j + n = allow b i j
         else allow c i j = allow b i j

theorem move_equations :
    Equations (movementRules s d n) (read b) (read c) ↔ Implicit b c s d n ∧ Unspent b c := by
  rw [components]
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : i = s <;> by_cases g : i = d <;>
      simp_all [movementRules,equation,Equation.holds,addAt]
  · simp [Unspent,movementRules,equation,Equation.holds]

theorem spend_equations :
    Equations (.debit (.limit ⟨s⟩ ⟨t⟩) n :: movementRules s d n) (read b) (read c) ↔
      Implicit b c s d n ∧ Spent b c s t n := by
  rw [components]
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : i = s <;> by_cases g : i = d <;>
      simp_all [movementRules,equation,Equation.holds,addAt]
  · apply forall_congr'; intro i; apply forall_congr'; intro j
    by_cases h : i = s ∧ j = t <;> simp [movementRules,equation,Equation.holds,h]

theorem implied_debit (nd : u.Nodup) (hs : s ∈ u) (hd : d ∈ u)
    (w : Well u b) (inv : invariantHolds u (read c)) (ctx : Context Key)
    (eq : Equations (move ctx ⟨s⟩ ⟨d⟩ n).changes (read b) (read c)) :
    n ≤ bal b s ∧ bal c s + n = bal b s + (if s = d then n else 0) := by
  have h := (solve nd hs hd (invariant_eq.mp inv |>.trans w.total.symm)).mp
    (move_equations.mp eq).1
  exact ⟨h.1, by simpa [addAt] using h.2 s⟩

#print axioms implied_debit
theorem forall_account (p : ERC20.Account → Prop) : (∀ a, p a) ↔ ∀ i, p ⟨i⟩ :=
  ⟨fun h i => h ⟨i⟩, fun h a => h a.owner⟩

theorem flow_iff (hs : s ≠ 0) (hd : d ≠ 0) :
    Flow b c s d n ↔ ERC20.transfer (balances b) (balances c) ⟨s⟩ ⟨d⟩ n := by
  simp [Flow, ERC20.transfer, ERC20.zero, hs, hd, balances, addAt, forall_account]

theorem same_iff : Unspent b c ↔ allowances c = allowances b := by
  constructor
  · intro h; funext i j; exact h i.owner j.owner
  · intro h i j; exact congrFun (congrFun h ⟨i⟩) ⟨j⟩

theorem spend_iff (hs : s ≠ 0) (ht : t ≠ 0) : Spent b c s t n ↔
    n ≤ allow b s t ∧
    ERC20.approve (allowances b) (allowances c) ⟨s⟩ ⟨t⟩ (allow b s t - n) := by
  simp [Spent, ERC20.approve, ERC20.zero, hs, ht, allowances, forall_account]
  constructor
  · intro h
    have g := h s t
    simp at g
    refine ⟨g.1, fun i j => ?_⟩
    split
    · obtain ⟨rfl,rfl⟩ := ‹i = s ∧ j = t›; omega
    · exact (ite_eq_right (by assumption)).mp (h i j)
  · rintro ⟨hn,h⟩ i j
    rw [h]
    split
    · obtain ⟨rfl,rfl⟩ := ‹i = s ∧ j = t›; omega
    · rfl

theorem approve_equations (hs : s ≠ 0) (ht : t ≠ 0) :
    Equations [.assign (.limit ⟨s⟩ ⟨t⟩) n] (read b) (read c) ↔
    balances c = balances b ∧ ERC20.approve (allowances b) (allowances c) ⟨s⟩ ⟨t⟩ n := by
  rw [components]
  apply and_congr
  · simp [equation,Equation.holds,funext_iff,balances,forall_account]
  · simp [ERC20.approve, ERC20.zero, hs, ht, allowances, forall_account]
    apply forall_congr'; intro i; apply forall_congr'; intro j
    by_cases h : i = s ∧ j = t <;> simp [equation,Equation.holds,h]

theorem unchanged : Equations [] (read b) (read c) ↔ c = b := by
  rw [components]
  simp [equation,Equation.holds]
  constructor
  · rintro ⟨h,g⟩; funext k; cases k with
    | balance i => exact h i
    | allowance i j => exact g i j
  · rintro rfl; simp

end Fixed.Certificate
