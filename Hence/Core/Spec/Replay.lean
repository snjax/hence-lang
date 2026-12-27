import Hence.Core.Spec.Explained
import Hence.Core.Spec.Sum

/-!
Recorded runs checked against the semantics. A choice and a commit in `Meaning`
are not computable, so a record brings the chosen numbers and `play` tests that
they are the right ones among all natural numbers. `Spec.replays_sound`: an
accepted record is a run of `Spec.enter`, `Spec.create` or `Spec.reenter`.

Not every specification can be replayed: a condition of a choice has to be a
polynomial inequality with one change of sign, and an unknown field has to
follow from a `sum` invariant. Otherwise the record is refused.
-/
namespace Hence.Core.Spec

/- ## Polynomials in the chosen number -/

/-- Integer coefficients, the constant one first. -/
abbrev Poly := List Int

namespace Poly

def eval : Poly → Nat → Int
  | [], _ => 0
  | c :: cs, m => c + m * eval cs m

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : Int) (p : Poly) : Poly := p.map (a * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def pow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => mul p (pow p n)

theorem eval_add : ∀ (p q : Poly) (m : Nat), (add p q).eval m = p.eval m + q.eval m
  | [], q, m => by simp [add,eval]
  | a :: p, [], m => by simp [add,eval]
  | a :: p, b :: q, m => by simp only [add,eval,eval_add p q m]; rw [Int.mul_add]; omega

theorem eval_scale (a : Int) : ∀ (p : Poly) (m : Nat), (scale a p).eval m = a * p.eval m
  | [], m => by simp [scale,eval]
  | c :: p, m => by
    have := eval_scale a p m
    simp only [scale] at this
    simp only [scale,List.map_cons,eval,this,Int.mul_add]
    rw [Int.mul_left_comm]

theorem eval_mul : ∀ (p q : Poly) (m : Nat), (mul p q).eval m = p.eval m * q.eval m
  | [], q, m => by simp [mul,eval]
  | a :: p, q, m => by
    simp only [mul,eval_add,eval_scale,eval,eval_mul p q m,Int.zero_add,Int.add_mul,Int.mul_assoc]

theorem eval_pow (p : Poly) (m : Nat) : ∀ n, (pow p n).eval m = p.eval m ^ n
  | 0 => by simp [pow,eval]
  | n+1 => by simp only [pow,eval_mul,eval_pow p m n,Int.pow_succ]; rw [Int.mul_comm]

/-- The coefficients change their sign at most once, from negative to positive. -/
def rises : Poly → Bool
  | [] => true
  | c :: cs => (0 ≤ c && cs.all (0 ≤ ·)) || (c ≤ 0 && rises cs)

theorem mono : ∀ (p : Poly), p.all (0 ≤ ·) = true → ∀ {a b : Nat}, a ≤ b → 0 ≤ p.eval a ∧ p.eval a ≤ p.eval b
  | [], _, a, b, _ => by simp [eval]
  | c :: cs, h, a, b, ab => by
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have ⟨pos,le⟩ := mono cs h.2 ab
    have : (a:Int) * eval cs a ≤ b * eval cs b := Int.mul_le_mul (by omega) le pos (by omega)
    have := Int.mul_nonneg (Int.natCast_nonneg a) pos
    simp only [eval]
    omega

/-- Once it is not negative, it stays so and grows. -/
theorem rises_mono : ∀ (p : Poly), p.rises = true → ∀ {a b : Nat}, 1 ≤ a → a ≤ b → 0 ≤ p.eval a →
    p.eval a ≤ p.eval b
  | [], _, a, b, _, _, _ => by simp [eval]
  | c :: cs, h, a, b, one, ab, pos => by
    simp only [rises,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hc,hs⟩ | ⟨hc,hs⟩
    · exact (mono (c :: cs) (by simp only [List.all_cons,hs]; simpa using hc) ab).2
    · simp only [eval] at pos ⊢
      have inner : 0 ≤ eval cs a := by
        refine Int.not_lt.mp fun neg => ?_
        have : (a:Int) * eval cs a < 0 := Int.mul_neg_of_pos_of_neg (by omega) neg
        omega
      have le := rises_mono cs hs one ab inner
      have : (a:Int) * eval cs a ≤ b * eval cs b := Int.mul_le_mul (by omega) le inner (by omega)
      omega

end Poly

/-- The value as a polynomial in the variable that follows `env`. -/
def Expr.poly (s : State) (c : Ctx) (env : List Nat) (e : Expr) : Option Poly :=
  match e.eval s c env with
  | some v => some [(v:Int)]
  | none => match e with
    | .var i => if i = env.length then some [0,1] else none
    | .op .add x y => do return Poly.add (← x.poly s c env) (← y.poly s c env)
    | .op .mul x y => do return Poly.mul (← x.poly s c env) (← y.poly s c env)
    | .op .pow x y => do return Poly.pow (← x.poly s c env) (← y.eval s c env)
    | .ite p x y => do if (← p.eval s c env) = 0 then y.poly s c env else x.poly s c env
    | _ => none

theorem poly_eval {s : State} {c : Ctx} {env : List Nat} : ∀ {e : Expr} {P : Poly}, e.poly s c env = some P →
    ∀ m, ∃ v, e.eval s c (env ++ [m]) = some v ∧ P.eval m = (v:Int) := by
  intro e
  fun_induction Expr.poly s c env e with
  | case1 e v h => intro P hp m; cases hp; exact ⟨v,eval_more _ _ _ _ _ _ h,by simp [Poly.eval]⟩
  | case2 e =>
    intro P hp m
    cases hp
    exact ⟨m,by simp [Expr.eval],by simp [Poly.eval]⟩
  | case3 i => intro P hp; cases hp
  | case4 x y _ ix iy =>
    intro P hp m
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hp
    obtain ⟨p,hx,q,hy,rfl⟩ := hp
    obtain ⟨a,ea,pa⟩ := ix hx m
    obtain ⟨b,eb,pb⟩ := iy hy m
    exact ⟨a+b,by simp [Expr.eval,ea,eb,Op.apply],by simp [Poly.eval_add,pa,pb]⟩
  | case5 x y _ ix iy =>
    intro P hp m
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hp
    obtain ⟨p,hx,q,hy,rfl⟩ := hp
    obtain ⟨a,ea,pa⟩ := ix hx m
    obtain ⟨b,eb,pb⟩ := iy hy m
    exact ⟨a*b,by simp [Expr.eval,ea,eb,Op.apply],by simp [Poly.eval_mul,pa,pb]⟩
  | case6 x y _ ix =>
    intro P hp m
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hp
    obtain ⟨p,hx,n,hy,rfl⟩ := hp
    obtain ⟨a,ea,pa⟩ := ix hx m
    exact ⟨a^n,by simp [Expr.eval,ea,eval_more _ _ _ [m] _ _ hy,Op.apply],by simp [Poly.eval_pow,pa]⟩
  | case7 p x y _ iy ix =>
    intro P hp m
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hp
    obtain ⟨v,hv,hp⟩ := hp
    by_cases z : v = 0
    · obtain ⟨b,eb,pb⟩ := iy (by simpa [z] using hp) m
      exact ⟨b,by simp [Expr.eval,eval_more _ _ _ [m] _ _ hv,z,eb],pb⟩
    · obtain ⟨b,eb,pb⟩ := ix (by simpa [z] using hp) m
      exact ⟨b,by simp [Expr.eval,eval_more _ _ _ [m] _ _ hv,z,eb],pb⟩
  | case8 => intro P hp; cases hp

/-- The condition holds exactly where the polynomial is not negative. -/
def Expr.sign (s : State) (c : Ctx) (env : List Nat) : Expr → Option Poly
  | .op .le x y => do return Poly.add (← y.poly s c env) (Poly.scale (-1) (← x.poly s c env))
  | .op .lt x y => do return Poly.add (← y.poly s c env) (Poly.add [-1] (Poly.scale (-1) (← x.poly s c env)))
  | _ => none

theorem sign_iff {s : State} {c : Ctx} {env : List Nat} {e : Expr} {P : Poly} (h : e.sign s c env = some P)
    (m : Nat) : e.True s c (env ++ [m]) ↔ 0 ≤ P.eval m := by
  unfold Expr.sign at h
  split at h
  · next x y =>
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨q,hy,p,hx,rfl⟩ := h
    obtain ⟨a,ea,pa⟩ := poly_eval hx m
    obtain ⟨b,eb,pb⟩ := poly_eval hy m
    simp only [Expr.True,Expr.eval,ea,eb,Op.apply,Poly.eval_add,Poly.eval_scale,pa,pb,Option.bind_eq_bind,Option.bind_some]
    split <;> simp <;> omega
  · next x y =>
    simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨q,hy,p,hx,rfl⟩ := h
    obtain ⟨a,ea,pa⟩ := poly_eval hx m
    obtain ⟨b,eb,pb⟩ := poly_eval hy m
    simp only [Expr.True,Expr.eval,ea,eb,Op.apply,Poly.eval_add,Poly.eval_scale,pa,pb,Option.bind_eq_bind,
      Option.bind_some,Poly.eval]
    split <;> simp <;> omega
  · cases h

/-- `n` is the requested number. For an equation `d` is the difference of its sides. -/
def Poly.picks (P : Poly) (n : Nat) : Choice → Bool
  | .least => 0 ≤ P.eval n && (n = 0 || (P.rises && P.eval 0 < 0 && P.eval (n-1) < 0))
  | .greatest =>
    let Q := add [-1] (scale (-1) P)
    0 ≤ P.eval n && Q.rises && 0 ≤ Q.eval (n+1)
  | .only =>
    let Q := add [-1] P
    P.eval n = 0 && Q.rises && 0 ≤ Q.eval (n+1) && (n = 0 || (P.rises && P.eval 0 < 0 && P.eval (n-1) < 0))

theorem Poly.below {P : Poly} {n : Nat} (h : n = 0 ∨ (P.rises = true ∧ P.eval 0 < 0) ∧ P.eval (n-1) < 0)
    {m : Nat} (pos : 0 ≤ P.eval m) : n ≤ m := by
  rcases h with rfl | ⟨⟨up,zero⟩,last⟩
  · omega
  · refine Nat.not_lt.mp fun lt => ?_
    cases m with
    | zero => omega
    | succ m =>
      have := rises_mono P up (a := m+1) (b := n-1) (by omega) (by omega) pos
      omega

def Expr.picks (s : State) (c : Ctx) (env : List Nat) (e : Expr) (k : Choice) (n : Nat) : Bool :=
  match k, e with
  | .only, .op .eq x y => match x.poly s c env, y.poly s c env with
    | some p, some q => (Poly.add q (Poly.scale (-1) p)).picks n .only || (Poly.add p (Poly.scale (-1) q)).picks n .only
    | _, _ => false
  | .only, _ => false
  | k, e => match e.sign s c env with
    | some P => P.picks n k
    | none => false

theorem picks_sound {s : State} {c : Ctx} {env : List Nat} {e : Expr} {k : Choice} {n : Nat}
    (h : e.picks s c env k n = true) : k.Picks (fun n => e.True s c (env ++ [n])) n := by
  unfold Expr.picks at h
  split at h
  · next x y =>
    split at h
    · next p q hx hy =>
      have zero : ∀ m, (Expr.op .eq x y).True s c (env ++ [m]) ↔ p.eval m = q.eval m := by
        intro m
        obtain ⟨a,ea,pa⟩ := poly_eval hx m
        obtain ⟨b,eb,pb⟩ := poly_eval hy m
        simp only [Expr.True,Expr.eval,ea,eb,Op.apply,pa,pb,Option.bind_eq_bind,Option.bind_some]
        split <;> simp <;> omega
      have main : ∀ P : Poly, P.picks n .only = true → (∀ m, P.eval m = 0 ↔ p.eval m = q.eval m) →
          Choice.only.Picks (fun n => (Expr.op .eq x y).True s c (env ++ [n])) n := by
        intro P hP iff
        simp only [Poly.picks,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hP
        obtain ⟨⟨⟨at',up⟩,next⟩,low⟩ := hP
        refine ⟨(zero n).mpr ((iff n).mp at'),fun m hm => ?_⟩
        have hm := (iff m).mpr ((zero m).mp hm)
        have := Poly.below low (m := m) (by omega)
        refine Nat.le_antisymm (Nat.not_lt.mp fun lt => ?_) this
        have := Poly.rises_mono _ up (a := n+1) (b := m) (by omega) (by omega) next
        simp only [Poly.eval_add,Poly.eval] at this next
        omega
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact main _ h fun m => by simp only [Poly.eval_add,Poly.eval_scale]; omega
      · exact main _ h fun m => by simp only [Poly.eval_add,Poly.eval_scale]; omega
    · cases h
  · cases h
  · split at h
    · next P hP =>
      have iff := sign_iff hP
      cases k with
      | only => simp_all
      | least =>
        simp only [Poly.picks,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
        exact ⟨(iff n).mpr h.1,fun m hm => Poly.below h.2 ((iff m).mp hm)⟩
      | greatest =>
        simp only [Poly.picks,Bool.and_eq_true,decide_eq_true_eq] at h
        refine ⟨(iff n).mpr h.1.1,fun m hm => Nat.not_lt.mp fun lt => ?_⟩
        have := Poly.rises_mono _ h.1.2 (a := n+1) (b := m) (by omega) (by omega) h.2
        have hm := (iff m).mp hm
        have next := h.2
        simp only [Poly.eval_add,Poly.eval_scale,Poly.eval] at this next
        omega
    · cases h

/-- No number satisfies the condition, or there is no greatest one because all large numbers do. -/
def Expr.never (s : State) (c : Ctx) (env : List Nat) (e : Expr) (k : Choice) : Bool :=
  match e.sign s c env with
  | some P => ((Poly.scale (-1) P).all (0 ≤ ·) && P.eval 0 < 0) || (k = .greatest && P.rises && 0 ≤ P.eval 1)
  | none => false

theorem never_sound {s : State} {c : Ctx} {env : List Nat} {e : Expr} {k : Choice} (h : e.never s c env k = true) :
    (¬ ∃ n, k.Picks (fun n => e.True s c (env ++ [n])) n) ∧ ¬ (k = .only ∧ ∃ n, e.True s c (env ++ [n])) := by
  unfold Expr.never at h
  split at h
  · next P hP =>
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨⟨rfl,up⟩,one⟩
    · have no : ∀ m, ¬ e.True s c (env ++ [m]) := fun m => by
        rw [sign_iff hP]
        have := (Poly.mono _ h.1 (Nat.zero_le m)).2
        simp only [Poly.eval_scale] at this
        omega
      exact ⟨fun ⟨n,hn⟩ => no n (by cases k <;> exact hn.1),fun ⟨_,n,hn⟩ => no n hn⟩
    · refine ⟨fun ⟨n,_,top⟩ => ?_,fun h => by cases h.1⟩
      have := Poly.rises_mono P up (a := 1) (b := n+1) (by omega) (by omega) one
      have := top (n+1) ((sign_iff hP _).mpr (by omega))
      omega
  · cases h

/- ## Finite states -/

/-- The first entry of a place counts. All other places hold zero. -/
abbrev Store := List ((String × List Nat) × Nat)

namespace Store

def state (l : Store) : State := fun t ks => (l.lookup (t,ks)).getD 0

theorem state_cons (l : Store) (q : String × List Nat) (v : Nat) (t : String) (ks : List Nat) :
    state ((q,v) :: l) t ks = if (t,ks) = q then v else l.state t ks := by
  simp only [state,List.lookup_cons]
  by_cases h : (t,ks) = q
  · subst h; simp
  · have : ((t,ks) == q) = false := by simpa using h
    simp [this,h]

/-- A place that holds something else than zero has an entry. -/
theorem entry {l : Store} {t : String} {ks : List Nat} (h : l.state t ks ≠ 0) :
    ((t,ks),l.state t ks) ∈ l := by
  induction l with
  | nil => simp [state] at h
  | cons x l ih =>
    obtain ⟨q,v⟩ := x
    rw [state_cons] at h ⊢
    split
    · next e => subst e; exact List.mem_cons_self
    · next e => rw [ite_eq_right e] at h; exact List.mem_cons_of_mem _ (ih h)

def same (a b : Store) : Bool := (a ++ b).all fun ((t,ks),_) => a.state t ks == b.state t ks

theorem same_sound {a b : Store} (h : a.same b = true) : a.state = b.state := by
  funext t ks
  simp only [same,List.all_eq_true,beq_iff_eq] at h
  by_cases ha : a.state t ks = 0
  · by_cases hb : b.state t ks = 0
    · rw [ha,hb]
    · exact h _ (List.mem_append_right _ (entry hb))
  · exact h _ (List.mem_append_left _ (entry ha))

def update (l : Store) (us : List Update) : Store :=
  us.map (fun u => ((u.table,u.keys),result (deltas us u.table u.keys) (l.state u.table u.keys))) ++ l

theorem update_state (l : Store) (us : List Update) : (l.update us).state = l.state.update us := by
  funext t ks
  have go : ∀ vs : List Update,
      state (vs.map (fun u => ((u.table,u.keys),result (deltas us u.table u.keys) (l.state u.table u.keys))) ++ l) t ks =
      if (∃ u ∈ vs, u.table = t ∧ u.keys = ks) then result (deltas us t ks) (l.state t ks) else l.state t ks := by
    intro vs
    induction vs with
    | nil => simp
    | cons u vs ih =>
      rw [List.map_cons,List.cons_append,state_cons,ih]
      by_cases e : (t,ks) = (u.table,u.keys)
      · cases e; simp
      · have : ¬ (u.table = t ∧ u.keys = ks) := fun ⟨a,b⟩ => e (by rw [a,b])
        simp [e,this]
  rw [update,go]
  simp only [State.update]
  split
  · rfl
  · next none_ =>
    have : deltas us t ks = [] := by
      simp only [deltas,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.and_eq_true,beq_iff_eq]
      exact fun u hu e => none_ ⟨u,hu,e⟩
    simp [this,result,assigned,debits,credits]

def typed (l : Store) (tables : List Table) : Bool :=
  tables.all fun r => r.value.has 0 && l.all fun ((t,_),v) => r.name != t || r.value.has v

theorem typed_sound {l : Store} {tables : List Table} (h : l.typed tables = true) : Typed tables l.state := by
  intro r hr ks
  simp only [typed,List.all_eq_true,Bool.and_eq_true] at h
  by_cases z : l.state r.name ks = 0
  · rw [z]; exact (h r hr).1
  · simpa using (h r hr).2 _ (entry z)

def untyped (l : Store) (tables : List Table) : Bool :=
  tables.any fun r => l.any fun ((t,ks),_) => r.name == t && !r.value.has (l.state t ks)

theorem untyped_sound {l : Store} {tables : List Table} (h : l.untyped tables = true) : ¬ Typed tables l.state := by
  intro typed
  simp only [untyped,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨r,hr,⟨⟨t,ks⟩,v⟩,_,rfl,bad⟩ := h
  have := typed r hr ks
  simp [bad] at this

end Store

/- ## Totals -/

theorem sum_zero {α} {f : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons,List.sum_cons,h a List.mem_cons_self]
    rw [sum_zero fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sum_differ {α} [DecidableEq α] {f g : α → Nat} {k : α} (off : ∀ x, x ≠ k → f x = g x) (zero : g k = 0) :
    ∀ {l : List α}, l.Nodup → k ∈ l → (l.map f).sum = (l.map g).sum + f k
  | [], _, h => by cases h
  | a :: l, nd, h => by
    simp only [List.map_cons,List.sum_cons]
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    by_cases e : a = k
    · subst e
      have : (l.map f) = l.map g := List.map_congr_left fun x hx => off x fun e => notin (e ▸ hx)
      rw [this,zero]; omega
    · rw [sum_differ off zero nd ((List.mem_cons.mp h).resolve_left fun h => e h.symm),off a e]
      omega

namespace Store

def keys (l : Store) (t : String) : List (List Nat) := distinct ((l.filter (·.1.1 == t)).map (·.1.2))

theorem mem_keys {l : Store} {t : String} {ks : List Nat} (h : l.state t ks ≠ 0) : ks ∈ l.keys t := by
  rw [keys,mem_distinct,List.mem_map]
  exact ⟨_,List.mem_filter.mpr ⟨entry h,by simp⟩,rfl⟩

def objects (l : Store) (t : String) (tys : List Ty) : List (List Nat) := (l.keys t).filter (keysFit tys)

def total (l : Store) (t : String) (tys : List Ty) : Nat := ((l.objects t tys).map (l.state t)).sum

theorem total_sound (l : Store) (t : String) (tys : List Ty) : Total l.state t tys (l.total t tys) :=
  Adds.of _ ((nodup_distinct _).filter _) (fun _ h => by simpa using (List.mem_filter.mp h).2)
    fun _ o h => List.mem_filter.mpr ⟨mem_keys h,by simpa using o⟩

/- ## Conditions about every key -/

/-- All numbers that occur in keys. -/
def marks (l : Store) : List Nat := distinct (l.flatMap (·.1.2))

theorem mem_marks {l : Store} {t : String} {ks : List Nat} {n : Nat} (h : l.state t ks ≠ 0) (mem : n ∈ ks) :
    n ∈ l.marks := mem_distinct.mpr (List.mem_flatMap.mpr ⟨_,entry h,mem⟩)

end Store

/-- The expression is a key that occurs nowhere. -/
def Expr.hidden (env : List (Option Nat)) : Expr → Bool
  | .var i => env[i]? == some none
  | _ => false

mutual
/-- The expression has a value, whatever the keys are that occur nowhere. -/
def Expr.defined (env : List (Option Nat)) : Expr → Bool
  | .lit _ | .ctx _ => true
  | .var i => env[i]?.isSome
  | .read _ keys => allDefined env keys
  | .op o x y => (match o with | .sub | .div | .mod => false | _ => true) && x.defined env && y.defined env
  | .ite p x y => p.defined env && x.defined env && y.defined env
def allDefined (env : List (Option Nat)) : List Expr → Bool
  | [] => true
  | e :: es => e.defined env && allDefined env es
end

mutual
/-- The value if some keys are only known to occur nowhere in the state. They are `none` in `env`. -/
def Expr.blind (l : Store) (c : Ctx) (env : List (Option Nat)) : Expr → Option Nat
  | .lit n => some n
  | .var i => env[i]?.join
  | .ctx a => some (c.get a)
  | .read t keys => match blindKeys l c env keys with
    | some (some ks) => some (l.state t ks)
    | some none => some 0
    | none => none
  | .op o x y => do o.apply (← x.blind l c env) (← y.blind l c env)
  | .ite p x y => match p.blind l c env with
    | some b => if b = 0 then y.blind l c env else x.blind l c env
    | none =>
      -- An unknown condition does not matter if both sides are the same, as in `count > i || amount(i) == 0`.
      if p.defined env then
        match x.blind l c env, y.blind l c env with
        | some a, some b => if a = b then some a else none
        | _, _ => none
      else none
/-- `some none` if one of the keys occurs nowhere. -/
def blindKeys (l : Store) (c : Ctx) (env : List (Option Nat)) : List Expr → Option (Option (List Nat))
  | [] => some (some [])
  | e :: es => match blindKeys l c env es, e.blind l c env with
    | some (some ks), some n => some (some (n :: ks))
    | some none, some _ => some none
    | some _, none => if e.hidden env then some none else none
    | none, _ => none
end

structure Hides (l : Store) (env : List (Option Nat)) (ks : List Nat) : Prop where
  known : ∀ (i n : Nat), env[i]? = some (some n) → ks[i]? = some n
  new : ∀ (i : Nat), env[i]? = some none → ∃ n, ks[i]? = some n ∧ n ∉ l.marks

mutual
theorem defined_eval {l : Store} {c : Ctx} {env : List (Option Nat)} {vs : List Nat} (h : Hides l env vs) :
    ∀ (e : Expr), e.defined env = true → ∃ v, e.eval l.state c vs = some v
  | .lit n, _ => ⟨n,by simp [Expr.eval]⟩
  | .ctx a, _ => ⟨c.get a,by simp [Expr.eval]⟩
  | .var i, e => by
    rw [Expr.defined] at e
    rw [Expr.eval]
    cases x : env[i]? with
    | none => simp [x] at e
    | some o =>
      cases o with
      | none => obtain ⟨n,hn,_⟩ := h.new i x; exact ⟨n,hn⟩
      | some n => exact ⟨n,h.known i n x⟩
  | .read t keys, e => by
    rw [Expr.defined] at e
    obtain ⟨ks,ek⟩ := allDefined_eval (c := c) h keys e
    exact ⟨l.state t ks,by simp [Expr.eval,ek]⟩
  | .op o x y, e => by
    simp only [Expr.defined,Bool.and_eq_true] at e
    obtain ⟨a,ea⟩ := defined_eval (c := c) h x e.1.2
    obtain ⟨b,eb⟩ := defined_eval (c := c) h y e.2
    have k := e.1.1
    cases o <;> simp [Expr.eval,ea,eb,Op.apply] at k ⊢
  | .ite p x y, e => by
    simp only [Expr.defined,Bool.and_eq_true] at e
    obtain ⟨a,ea⟩ := defined_eval (c := c) h p e.1.1
    obtain ⟨b,eb⟩ := defined_eval (c := c) h x e.1.2
    obtain ⟨d,ed⟩ := defined_eval (c := c) h y e.2
    by_cases z : a = 0
    · exact ⟨d,by simp [Expr.eval,ea,ed,z]⟩
    · exact ⟨b,by simp [Expr.eval,ea,eb,z]⟩
theorem allDefined_eval {l : Store} {c : Ctx} {env : List (Option Nat)} {vs : List Nat} (h : Hides l env vs) :
    ∀ (es : List Expr), allDefined env es = true → ∃ ks, evalAll l.state c vs es = some ks
  | [], _ => ⟨[],by simp [evalAll]⟩
  | x :: es, e => by
    simp only [allDefined,Bool.and_eq_true] at e
    obtain ⟨n,hn⟩ := defined_eval (c := c) h x e.1
    obtain ⟨ks,ek⟩ := allDefined_eval (c := c) h es e.2
    exact ⟨n :: ks,by simp [evalAll,hn,ek]⟩
end

mutual
theorem blind_eval {l : Store} {c : Ctx} {env : List (Option Nat)} {vs : List Nat} (h : Hides l env vs) :
    ∀ (e : Expr) (v : Nat), e.blind l c env = some v → e.eval l.state c vs = some v
  | .lit _, _, e | .ctx _, _, e => by simpa [Expr.blind,Expr.eval] using e
  | .var i, v, e => by
    rw [Expr.blind] at e
    rw [Expr.eval]
    cases x : env[i]? with
    | none => simp [x] at e
    | some o => exact h.known i v (by rw [x]; congr 1; simpa [x] using e)
  | .read t keys, v, e => by
    rw [Expr.blind] at e
    simp only [Expr.eval]
    split at e
    · next ks hk => rw [blindKeys_known h keys ks hk]; simpa using e
    · next hk =>
      obtain ⟨ks,ek,n,mem,new⟩ := blindKeys_new h keys hk
      rw [ek]
      have : l.state t ks = 0 := Decidable.byContradiction fun z => new (Store.mem_marks z mem)
      simpa [this] using e
    · cases e
  | .op o x y, v, e => by
    simp only [Expr.blind,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨a,ea,b,eb,e⟩ := e
    simp [Expr.eval,blind_eval h x a ea,blind_eval h y b eb,e]
  | .ite p x y, v, e => by
    rw [Expr.blind] at e
    split at e
    · next a ea =>
      simp only [Expr.eval,blind_eval h p a ea,Option.bind_eq_bind,Option.bind_some]
      split at e
      · next z => rw [ite_eq_left z]; exact blind_eval h y v e
      · next z => rw [ite_eq_right z]; exact blind_eval h x v e
    · split at e
      · next d =>
        obtain ⟨a,ea⟩ := defined_eval (c := c) h p d
        split at e
        · next hx hy =>
          split at e
          · next same =>
            cases e
            have ex := blind_eval h x _ hx
            have ey := blind_eval h y _ hy
            simp only [Expr.eval,ea,ex,ey,Option.bind_eq_bind,Option.bind_some,same,ite_self]
          · cases e
        · cases e
      · cases e
theorem blindKeys_known {l : Store} {c : Ctx} {env : List (Option Nat)} {vs : List Nat} (h : Hides l env vs) :
    ∀ (es : List Expr) (ks : List Nat), blindKeys l c env es = some (some ks) → evalAll l.state c vs es = some ks
  | [], ks, e => by simpa [blindKeys,evalAll] using e
  | x :: es, ks, e => by
    rw [blindKeys] at e
    split at e
    · next ks' n hk hx => cases e; simp [evalAll,blind_eval h x n hx,blindKeys_known h es ks' hk]
    · cases e
    · split at e <;> cases e
    · cases e
theorem blindKeys_new {l : Store} {c : Ctx} {env : List (Option Nat)} {vs : List Nat} (h : Hides l env vs) :
    ∀ (es : List Expr), blindKeys l c env es = some none →
      ∃ ks, evalAll l.state c vs es = some ks ∧ ∃ n ∈ ks, n ∉ l.marks
  | [], e => by simp [blindKeys] at e
  | x :: es, e => by
    rw [blindKeys] at e
    split at e
    · cases e
    · next n hk hx =>
      obtain ⟨ks,ek,m,mem,new⟩ := blindKeys_new h es hk
      exact ⟨n :: ks,by simp [evalAll,blind_eval h x n hx,ek],m,List.mem_cons_of_mem _ mem,new⟩
    · next o hk hx =>
      split at e
      · next hid =>
        cases x with
        | var i =>
          obtain ⟨n,hn,new⟩ := h.new i (by simpa [Expr.hidden] using hid)
          have : ∃ ks, evalAll l.state c vs es = some ks := by
            cases o with
            | none => exact (blindKeys_new h es hk).imp fun _ h => h.1
            | some ks => exact ⟨ks,blindKeys_known h es ks hk⟩
          obtain ⟨ks,ek⟩ := this
          exact ⟨n :: ks,by simp [evalAll,Expr.eval,hn,ek],n,List.mem_cons_self,new⟩
        | _ => cases hid
      · cases e
    · cases e
end

/-- Every key is one of the numbers that occur or an unnamed other one. -/
def shapes (marks : List Nat) : List Ty → List (List (Option Nat))
  | [] => [[]]
  | t :: ts => (none :: (marks.filter t.has).map some).flatMap fun o => (shapes marks ts).map (o :: ·)

theorem shape_of (l : Store) : ∀ {ts : List Ty} {ks : List Nat}, keysFit ts ks →
    ∃ env ∈ shapes l.marks ts, Hides l env ks
  | [], [], _ => ⟨[],by simp [shapes],by simp,by simp⟩
  | t :: ts, k :: ks, ⟨hk,h⟩ => by
    obtain ⟨env,mem,hides⟩ := shape_of l h
    by_cases m : k ∈ l.marks
    · refine ⟨some k :: env,List.mem_flatMap.mpr ⟨some k,by simp [m,hk],List.mem_map.mpr ⟨env,mem,rfl⟩⟩,?_,?_⟩
      · intro i n hi
        cases i with
        | zero => simpa using hi
        | succ i => exact hides.known i n (by simpa using hi)
      · intro i hi
        cases i with
        | zero => simp at hi
        | succ i => exact hides.new i (by simpa using hi)
    · refine ⟨none :: env,List.mem_flatMap.mpr ⟨none,by simp,List.mem_map.mpr ⟨env,mem,rfl⟩⟩,?_,?_⟩
      · intro i n hi
        cases i with
        | zero => simp at hi
        | succ i => exact hides.known i n (by simpa using hi)
      · intro i hi
        cases i with
        | zero => exact ⟨k,by simp,m⟩
        | succ i => exact hides.new i (by simpa using hi)
  | [], _ :: _, h | _ :: _, [], h => by cases h


namespace Projection

private theorem length_of_shape {ms : List Nat} {ts : List Ty} {σ} (m : σ ∈ shapes ms ts) :
    σ.length = ts.length := by
  induction ts generalizing σ with
  | nil => simp [shapes] at m; simp [m]
  | cons t ts ih =>
    obtain ⟨_,_,xs,mem,rfl⟩ := (show ∃ a ∈ none :: (ms.filter t.has).map some, ∃ xs ∈ shapes ms ts, a :: xs = σ
      by simpa only [shapes,List.mem_flatMap,List.mem_map] using m)
    simp [ih mem]

private theorem pair {l : Store} {a b : List Nat} {x y : List (Option Nat)}
    (hx : Hides l x a) (len : x.length = a.length) (hy : Hides l y b) : Hides l (x ++ y) (a ++ b) := by
  constructor
  · intro i n atKey
    by_cases h : i < x.length
    · rw [List.getElem?_append_left h] at atKey
      rw [List.getElem?_append_left (len ▸ h : i < a.length)]
      exact hx.known i n atKey
    · rw [List.getElem?_append_right (by omega)] at atKey
      rw [List.getElem?_append_right (by omega), ← len]
      exact hy.known _ n atKey
  · intro i fresh
    by_cases h : i < x.length
    · rw [List.getElem?_append_left h] at fresh
      rw [List.getElem?_append_left (len ▸ h : i < a.length)]
      exact hx.new i fresh
    · rw [List.getElem?_append_right (by omega)] at fresh
      rw [List.getElem?_append_right (by omega), ← len]
      exact hy.new _ fresh

theorem concrete {l : Store} (k : List Nat) : Hides l (k.map some) k := by
  constructor
  · intro i n eq
    simpa using eq
  · intro i eq
    simp at eq

/-- Candidate tuples are shared across all groups. Filter by the declared key types
    and de-duplicate before adding. Unnamed keys must contribute zero. -/
def support (patterns : List (List (Option Nat))) (ts : List Ty) :=
  (distinct (patterns.filterMap fun σ => if none ∈ σ then none else some (σ.map (·.getD 0)))).filter (keysFit ts)

def measure (l : Store) (ts : List Ty) (body : Expr) (group : List (Option Nat)) : Option Nat :=
  let patterns := shapes l.marks ts
  let read := fun σ => body.blind l nobody (group ++ σ)
  if patterns.all (fun σ => (read σ).any fun n => n == 0 || !σ.contains none) then
    some ((support patterns ts).map fun k => (read (k.map some)).getD 0).sum
  else none

theorem measured {l : Store} {ts : List Ty} {body : Expr} {group : List (Option Nat)} {os : List Nat} {v : Nat}
    (hg : Hides l group os) (size : group.length = os.length) (ok : measure l ts body group = some v) :
    ∃ f, (∀ k, keysFit ts k → body.eval l.state nobody (os ++ k) = some (f k)) ∧ Adds ts f v := by
  unfold measure at ok
  simp only [List.all_eq_true,Option.any_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  split at ok
  · rename_i checked
    cases ok
    let f := fun k : List Nat => (body.blind l nobody (group ++ k.map some)).getD 0
    have account (k) (fit : keysFit ts k) :
        body.eval l.state nobody (os ++ k) = some (f k) ∧
        (f k ≠ 0 → k ∈ support (shapes l.marks ts) ts) := by
      obtain ⟨σ, mem, hides⟩ := shape_of l fit
      obtain ⟨n,hn,side⟩ := checked σ mem
      have eval := blind_eval (pair hg size hides) body n hn
      by_cases missing : none ∈ σ
      · have zero : n = 0 := side.resolve_right (by simp [missing])
        have eq : f k = 0 := by
          unfold f
          cases e : body.blind l nobody (group ++ k.map some) with
          | none => rfl
          | some w =>
            have hw := blind_eval (pair hg size (concrete k)) body w e
            rw [eval,zero] at hw
            exact (Option.some.inj hw).symm
        exact ⟨by rw [eval,zero,eq], fun nz => (nz eq).elim⟩
      have named : σ = k.map some := by
        have len := (length_of_shape mem).trans (keysFit_length fit).symm
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map]
        cases h : σ[i]? with
        | none =>
          rw [List.getElem?_eq_none (by rw [← len]; exact List.getElem?_eq_none_iff.mp h)]
          rfl
        | some o =>
          cases o with
          | none => exact (missing (List.mem_iff_getElem?.mpr ⟨i,h⟩)).elim
          | some m => rw [hides.known _ _ h]; rfl
      subst σ
      refine ⟨by simp [eval,f,hn], fun _ => List.mem_filter.mpr ⟨mem_distinct.mpr ?_,by simpa using fit⟩⟩
      exact List.mem_filterMap.mpr ⟨_,mem,by simp [List.map_map,Function.comp_def]⟩
    exact ⟨f, fun k fit => (account k fit).1, Adds.of _ ((nodup_distinct _).filter _)
       (fun _ h => by simpa using (List.mem_filter.mp h).2) (fun k fit => (account k fit).2)⟩
  · cases ok

def accepts (l : Store) (outer ts : List Ty) (part total : Expr) : Bool :=
  (shapes l.marks outer).all fun σ =>
    (measure l ts part σ).any fun value => total.blind l nobody σ == some value

theorem accepts_sound {l : Store} {outer ts : List Ty} {part total : Expr}
    (ok : accepts l outer ts part total = true) : (Rule.sum outer ts part total).Holds l.state := by
  intro os fit
  obtain ⟨env,mem,hg⟩ := shape_of l fit
  simp only [accepts,List.all_eq_true,Option.any_eq_true,beq_iff_eq] at ok
  obtain ⟨value,hv,ht⟩ := ok env mem
  obtain ⟨f,e,a⟩ := measured hg ((length_of_shape mem).trans (keysFit_length fit).symm) hv
  exact ⟨f,value,blind_eval hg _ _ ht,e,a⟩

end Projection

def Rule.check (l : Store) : Rule → Bool
  | .holds p => p.True l.state nobody []
  | .every tys p => (shapes l.marks tys).all fun env => p.blind l nobody env == some 1
  | r@(.sum outer ts part total) =>
    match r.whole? with
    | some (t,keys,e) => e.eval l.state nobody [] == some (l.total t keys)
    | none => Projection.accepts l outer ts part total
  | .grows .. => true

theorem Rule.check_sound {l : Store} : ∀ {r : Rule}, r.check l = true → r.Holds l.state
  | .holds p, h => by simpa [Rule.check,Rule.Holds] using h
  | .every tys p, h => by
    intro ks fit
    obtain ⟨env,mem,hides⟩ := shape_of l fit
    simp only [Rule.check,List.all_eq_true,beq_iff_eq] at h
    exact blind_eval hides p 1 (h env mem)
  | .sum outer ts part total, h => by
    rw [Rule.check] at h
    split at h
    · next t keys e isWhole =>
      rw [Rule.whole?_eq isWhole]
      exact Rule.whole_holds.mpr ⟨_,beq_iff_eq.mp h,l.total_sound t keys⟩
    · exact Projection.accepts_sound h
  | .grows .., _ => trivial

def Rule.kept (l l' : Store) : Rule → Bool
  | .grows num den =>
    match num.eval l.state nobody [], den.eval l.state nobody [], num.eval l'.state nobody [], den.eval l'.state nobody [] with
    | some n, some d, some n', some d' => n * d' ≤ n' * d
    | _, _, _, _ => false
  | _ => true

theorem Rule.kept_sound {l l' : Store} {r : Rule} (h : r.kept l l' = true) : r.Keeps l.state l'.state := by
  cases r <;> try trivial
  simp only [Rule.kept] at h
  split at h
  · next n d n' d' e₁ e₂ e₃ e₄ => exact ⟨n,d,n',d',e₁,e₂,e₃,e₄,by simpa using h⟩
  · cases h

/-- The invariants and types hold after the change from `l` to `l'`. -/
def Store.valid (p : Spec) (first : Bool) (l l' : Store) : Bool :=
  l'.typed p.tables && p.invariants.all fun i => i.rule.check l' && (first || i.rule.kept l l')

theorem Store.valid_sound {p : Spec} {first : Bool} {l l' : Store} (h : l.valid p first l' = true) :
    Valid p l'.state ∧ (first = true ∨ ∀ i ∈ p.invariants, i.rule.Keeps l.state l'.state) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at h
  refine ⟨⟨typed_sound h.1,fun i hi => Rule.check_sound (h.2 i hi).1⟩,?_⟩
  cases first with
  | true => exact .inl rfl
  | false => exact .inr fun i hi => Rule.kept_sound (by simpa using (h.2 i hi).2)

/- ## Commit -/

mutual
/-- The table is not read. -/
def Expr.avoids (table : String) : Expr → Bool
  | .lit _ | .var _ | .ctx _ => true
  | .read t keys => t != table && avoidsAll table keys
  | .op _ x y => x.avoids table && y.avoids table
  | .ite p x y => p.avoids table && x.avoids table && y.avoids table
def avoidsAll (table : String) : List Expr → Bool
  | [] => true
  | e :: es => e.avoids table && avoidsAll table es
end

mutual
theorem avoids_eval {s s' : State} {table : String} (h : ∀ t, t ≠ table → s t = s' t) (c : Ctx) (env : List Nat) :
    ∀ e : Expr, e.avoids table = true → e.eval s c env = e.eval s' c env
  | .lit _, _ | .var _, _ | .ctx _, _ => by simp [Expr.eval]
  | .read t keys, a => by
    simp only [Expr.avoids,Bool.and_eq_true,bne_iff_ne] at a
    simp only [Expr.eval,avoidsAll_eval h c env keys a.2,h t a.1]
  | .op _ x y, a => by
    simp only [Expr.avoids,Bool.and_eq_true] at a
    simp only [Expr.eval,avoids_eval h c env x a.1,avoids_eval h c env y a.2]
  | .ite p x y, a => by
    simp only [Expr.avoids,Bool.and_eq_true] at a
    simp only [Expr.eval,avoids_eval h c env p a.1.1,avoids_eval h c env x a.1.2,avoids_eval h c env y a.2]
theorem avoidsAll_eval {s s' : State} {table : String} (h : ∀ t, t ≠ table → s t = s' t) (c : Ctx) (env : List Nat) :
    ∀ es : List Expr, avoidsAll table es = true → evalAll s c env es = evalAll s' c env es
  | [], _ => rfl
  | e :: es, a => by
    simp only [avoidsAll,Bool.and_eq_true] at a
    simp only [evalAll,avoids_eval h c env e a.1,avoidsAll_eval h c env es a.2]
end

/-- The places whose final value is unknown. -/
def unknowns (us : List Update) : List (String × List Nat) :=
  distinct ((us.filter fun u => solved [u.delta]).map fun u => (u.table,u.keys))

theorem solved_iff {us : List Update} {t : String} {ks : List Nat} :
    solved (deltas us t ks) = true ↔ (t,ks) ∈ unknowns us := by
  simp only [unknowns,mem_distinct,List.mem_map,List.mem_filter,solved,List.any_eq_true,deltas,Bool.and_eq_true,
    beq_iff_eq,List.any_cons,List.any_nil,Bool.or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨u,⟨hu,a,b⟩,rfl⟩,h⟩; exact ⟨u,⟨hu,h⟩,a,b⟩
  · rintro ⟨u,⟨hu,h⟩,a,b⟩; exact ⟨_,⟨u,⟨hu,a,b⟩,rfl⟩,h⟩

/-- The expression as `a * x + b`, where `x` stands at the place `(t,ks)` and everything else as in `base`. -/
def Expr.line (base : State) (t : String) (ks env : List Nat) : Expr → Option (Nat × Nat)
  | .lit n => some (0,n)
  | .var i => (env[i]?).map (0,·)
  | .ctx a => some (0,nobody.get a)
  | .read t' keys =>
    if avoidsAll t keys then (evalAll base nobody env keys).map fun ks' => if t' = t ∧ ks' = ks then (1,0) else (0,base t' ks')
    else none
  | .op o x y => match x.line base t ks env, y.line base t ks env with
    | some (a,b), some (c,d) =>
      if a = 0 ∧ c = 0 then (o.apply b d).map (0,·) else match o with
        | .add => some (a+c,b+d)
        | .mul => if a = 0 then some (b*c,b*d) else if c = 0 then some (a*d,b*d) else none
        | _ => none
    | _, _ => none
  | .ite p x y => match p.line base t ks env with
    | some (0,b) => if b = 0 then y.line base t ks env else x.line base t ks env
    | _ => none

theorem Expr.line_eval {base s : State} {t : String} {ks : List Nat} (off : ∀ t' ks', (t',ks') ≠ (t,ks) → s t' ks' = base t' ks')
    (env : List Nat) : ∀ (e : Expr) {a b : Nat}, e.line base t ks env = some (a,b) → e.eval s nobody env = some (a * s t ks + b)
  | .lit _, _, _, h | .ctx _, _, _, h => by
    simp only [line,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [eval]
  | .var i, _, _, h => by
    simp only [line,Option.map_eq_some_iff,Prod.mk.injEq] at h
    obtain ⟨n,e,rfl,rfl⟩ := h
    simp [eval,e]
  | .read t' keys, _, _, h => by
    simp only [line] at h
    split at h
    · next free =>
      obtain ⟨ks',e,found⟩ := Option.map_eq_some_iff.mp h
      clear h
      have same := avoidsAll_eval (s := s) (s' := base) (table := t)
        (fun u ne => funext fun k => off u k fun e => ne (Prod.mk.inj e).1) nobody env keys free
      simp only [eval,same,e]
      by_cases here : t' = t ∧ ks' = ks
      · simp only [here,and_self,ite_true,Prod.mk.injEq] at found
        simp [here.1,here.2,← found.1,← found.2]
      · simp only [ite_eq_right here,Prod.mk.injEq] at found
        simp [← found.1,← found.2,off t' ks' fun e => here (Prod.mk.inj e |> fun p => ⟨p.1,p.2⟩)]
    · cases h
  | .op o x y, _, _, h => by
    simp only [line] at h
    split at h
    · next a b c d ex ey =>
      simp only [eval,line_eval off env x ex,line_eval off env y ey]
      split at h
      · next z =>
        obtain ⟨n,e,h⟩ := Option.map_eq_some_iff.mp h
        cases h
        simp [z.1,z.2,e]
      · split at h
        · cases h
          simp only [Op.apply,Option.bind_eq_bind,Option.bind_some,Option.some.injEq]
          rw [Nat.add_mul]
          omega
        · split at h
          · next z =>
            cases h
            simp [Op.apply,z,Nat.mul_add,Nat.mul_assoc]
          · split at h
            · next z =>
              cases h
              simp [Op.apply,z,Nat.add_mul,Nat.mul_right_comm]
            · cases h
        · cases h
    · cases h
  | .ite p x y, _, _, h => by
    simp only [line] at h
    split at h
    · next b ep =>
      simp only [eval,line_eval off env p ep]
      split at h
      · next z => simpa [z] using line_eval off env y h
      · next z => simpa [z] using line_eval off env x h
    · cases h

/-- The only `x` with `a * x + b = c * x + d`, `some none` if there is none, and `none` if every `x` is one. -/
def crossing (a b c d : Nat) : Option (Option Nat) :=
  if a = c then if b = d then none else some none
  else
    let x := if c < a then (d-b) / (a-c) else (b-d) / (c-a)
    some (if a * x + b = c * x + d then some x else none)

theorem crossing_sound {a b c d x : Nat} {o : Option Nat} (h : crossing a b c d = some o) (e : a * x + b = c * x + d) : o = some x := by
  unfold crossing at h
  split at h
  · next same =>
    subst same
    split at h
    · cases h
    · omega
  · next ne =>
    have here : (if c < a then (d-b) / (a-c) else (b-d) / (c-a)) = x := by
      split
      · next lt =>
        have : d - b = x * (a-c) := by rw [Nat.mul_sub,Nat.mul_comm x a,Nat.mul_comm x c]; omega
        rw [this,Nat.mul_div_cancel _ (by omega)]
      · have : b - d = x * (c-a) := by rw [Nat.mul_sub,Nat.mul_comm x a,Nat.mul_comm x c]; omega
        rw [this,Nat.mul_div_cancel _ (by omega)]
    simp only [here,ite_eq_left e] at h
    exact (Option.some.inj h).symm

/-- The only value of this place that an equation allows, as in `weights == a + b`. A rule for every key is read at the keys of the place. -/
def Rule.pinned (base : State) (t : String) (ks : List Nat) : Rule → Option (Option Nat)
  | .holds (.op .eq x y) => both [] x y
  | .every tys (.op .eq x y) => if keysFit tys ks then both ks x y else none
  | _ => none
where
  both (env : List Nat) (x y : Expr) : Option (Option Nat) := do
    let (a,b) ← x.line base t ks env
    let (c,d) ← y.line base t ks env
    crossing a b c d

theorem Rule.pinned_sound {base s : State} {t : String} {ks : List Nat} (off : ∀ t' ks', (t',ks') ≠ (t,ks) → s t' ks' = base t' ks')
    {r : Rule} {o : Option Nat} (h : r.pinned base t ks = some o) (holds : r.Holds s) : o = some (s t ks) := by
  have both {env : List Nat} {x y : Expr} (h : pinned.both base t ks env x y = some o) (e : (Expr.op .eq x y).True s nobody env) :
      o = some (s t ks) := by
    simp only [pinned.both,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨a,b⟩,ex,⟨c,d⟩,ey,h⟩ := h
    refine crossing_sound h ?_
    simpa [Expr.True,Expr.eval,Expr.line_eval off env x ex,Expr.line_eval off env y ey,Op.apply] using e
  unfold pinned at h
  split at h
  · exact both h holds
  · split at h
    · next fit => exact both h (holds ks fit)
    · cases h
  · cases h

/-- The only value of this place that a `sum` invariant or an equation allows, `some none` if it
    allows none. The place holds zero in `base`. -/
def Store.forced (p : Spec) (base : Store) (t : String) (ks : List Nat) : Option (Option Nat) :=
  p.invariants.findSome? fun i => match i.rule.whole? with
    | some (table,tys,total) =>
      if table = t then
        if total.avoids t ∧ keysFit tys ks then (total.eval base.state nobody []).map fun n =>
          if n < base.total t tys then none else some (n - base.total t tys)
        else none
      else if ks = [] ∧ total = .read t [] then some (some (base.total table tys))
      else none
    | none => i.rule.pinned base.state t ks

theorem Store.forced_sound {p : Spec} {l : Store} {t : String} {ks : List Nat} {o : Option Nat}
    (h : Store.forced p (((t,ks),0) :: l) t ks = some o) {s : State}
    (off : ∀ t' ks', (t',ks') ≠ (t,ks) → s t' ks' = Store.state (((t,ks),0) :: l) t' ks')
    (rules : ∀ i ∈ p.invariants, i.rule.Holds s) : o = some (s t ks) := by
  let base : Store := ((t,ks),0) :: l
  have others : ∀ t', t' ≠ t → s t' = base.state t' := fun t' ne =>
    funext fun ks' => off t' ks' fun e => ne (Prod.mk.inj e).1
  obtain ⟨i,hi,e⟩ := List.exists_of_findSome?_eq_some h
  have holds := rules i hi
  split at e
  · next table tys total rule =>
    rw [Rule.whole?_eq rule] at holds
    obtain ⟨n',en,sums⟩ := Rule.whole_holds.mp holds
    split at e
    · next same =>
      subst same
      split at e
      · next both =>
        rw [avoids_eval others _ _ _ both.1] at en
        have en : total.eval (Store.state (((table,ks),0) :: l)) nobody [] = some n' := en
        rw [en,Option.map_some] at e
        have : Store.total (((table,ks),0) :: l) table tys + s table ks = n' := by
          have := (base.total_sound table tys).adds.diff sums.adds [ks] (by simp) (by simpa using both.2) fun x _ hx =>
            off table x fun e => hx (by simp [(Prod.mk.inj e).2])
          simpa [base,Store.state_cons] using this
        have e := (Option.some.inj e).symm
        rw [ite_eq_right (by omega)] at e
        rw [e]
        congr 1
        omega
      · cases e
    · next ne =>
      split at e
      · next own =>
        obtain ⟨rfl,rfl⟩ := own
        have e := (Option.some.inj e).symm
        simp only [Expr.eval,evalAll,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at en
        rw [e,en]
        congr 1
        exact (base.total_sound table tys).adds.unique (sums.adds.congr fun k _ => (congrFun (others table ne) k).symm)
      · cases e
  · exact Rule.pinned_sound off e holds

/-- The state after a commit, `some none` if it fails and `none` if `play` cannot tell. -/
def Store.commit (p : Spec) (first : Bool) (l : Store) (us : List Update) : Option (Option Store) :=
  if us = [] ∧ first = false then some (some l)
  else if us.any (fun u => clash (deltas us u.table u.keys)) then none
  else if ¬ us.all (fun u => funded (deltas us u.table u.keys) (l.state u.table u.keys)) then some none
  else if us.any (fun u => solved (deltas us u.table u.keys)) then
    match unknowns us with
    | [(t,ks)] => match Store.forced p (((t,ks),0) :: l.update us) t ks with
      | some (some v) =>
        if v < credits (deltas us t ks) then some none
        else
          let l' : Store := ((t,ks),v) :: ((t,ks),0) :: l.update us
          if l.valid p first l' then some (some l') else none
      | some none => some none
      | none => none
    | _ => none
  else
    let l' := l.update us
    if l'.untyped p.tables then some none
    else if l.valid p first l' then some (some l') else none

/-- With one unknown place there is at most one solution. -/
theorem solution_unique {p : Spec} {first : Bool} {l : Store} {us : List Update} {t : String} {ks : List Nat}
    {o : Option Nat} (one : unknowns us = [(t,ks)])
    (value : Store.forced p (((t,ks),0) :: l.update us) t ks = some o) {s : State}
    (sol : Solution p first us l.state s) :
    credits (deltas us t ks) ≤ s t ks ∧ o = some (s t ks) ∧
      s = Store.state (((t,ks),s t ks) :: ((t,ks),0) :: l.update us) := by
  obtain ⟨changes,⟨_,rules⟩,_⟩ := sol
  have off : ∀ t' ks', (t',ks') ≠ (t,ks) → s t' ks' = Store.state (((t,ks),0) :: l.update us) t' ks' := by
    intro t' ks' ne
    have := changes t' ks'
    have free : solved (deltas us t' ks') = false := by
      refine Bool.eq_false_iff.mpr fun e => ?_
      have := solved_iff.mp e
      rw [one] at this
      exact ne (List.mem_singleton.mp this)
    simp only [free,Bool.false_eq_true,ite_false] at this
    rw [Store.state_cons,ite_eq_right ne,Store.update_state]
    exact this
  have here : solved (deltas us t ks) = true := solved_iff.mpr (by rw [one]; exact List.mem_singleton.mpr rfl)
  refine ⟨by simpa [here] using changes t ks,Store.forced_sound value off rules,?_⟩
  funext t' ks'
  rw [Store.state_cons]
  split
  · next e => cases e; rfl
  · next ne => exact off t' ks' ne

theorem Store.commit_sound {p : Spec} {first : Bool} {l : Store} {us : List Update} {r : Option Store}
    (h : l.commit p first us = some r) :
    Spec.commit p first l.state us = match r with | some l' => .ok l'.state | none => .fail := by
  unfold Store.commit at h
  unfold Spec.commit
  split at h
  · next a => cases h; rw [ite_eq_left a]
  next a =>
  rw [ite_eq_right a]
  split at h
  · cases h
  next b =>
  rw [ite_eq_right b]
  split at h
  · next c => cases h; rw [ite_eq_left c]
  next c =>
  rw [ite_eq_right c]
  split at h
  · next d =>
    rw [ite_eq_left d]
    split at h
    · next t ks one =>
      split at h
      · next v value =>
        have unique := fun s => solution_unique (first := first) (s := s) one value
        split at h
        · next low =>
          cases h
          have none_ : ¬ ∃ s, Solution p first us l.state s := fun ⟨s,sol⟩ => by
            have ⟨a,b,_⟩ := unique s sol
            cases b
            omega
          rw [dite_eq_right fun ⟨s,b⟩ => none_ ⟨s,b.1⟩,ite_eq_right none_]
        · next high =>
          dsimp only at h
          split at h
          · next ok =>
            cases h
            have ⟨valid,keeps⟩ := Store.valid_sound ok
            let l' : Store := ((t,ks),v) :: ((t,ks),0) :: l.update us
            have hl : l' = ((t,ks),v) :: ((t,ks),0) :: l.update us := rfl
            have sol : Solution p first us l.state l'.state := by
              refine ⟨fun t' ks' => ?_,valid,keeps⟩
              dsimp only
              by_cases e : (t',ks') = (t,ks)
              · cases e
                have here : solved (deltas us t ks) = true :=
                  solved_iff.mpr (by rw [one]; exact List.mem_singleton.mpr rfl)
                rw [ite_eq_left here,hl,Store.state_cons,ite_eq_left rfl]
                omega
              · have free : ¬ solved (deltas us t' ks') = true := fun h => by
                  have := solved_iff.mp h
                  rw [one] at this
                  exact e (List.mem_singleton.mp this)
                rw [ite_eq_right free,hl,Store.state_cons,ite_eq_right e,Store.state_cons,ite_eq_right e,
                  Store.update_state]
                rfl
            have only : ∀ s, Solution p first us l.state s → s = l'.state := by
              intro s hs
              have ⟨_,x,same⟩ := unique s hs
              have : s t ks = v := (Option.some.inj x).symm
              rw [same,this,hl]
            have best : Best p first us l.state l'.state := by
              refine ⟨sol,fun s hs => ⟨fun u _ => ?_,.inl (only s hs)⟩⟩
              rw [only s hs]
              unfold Update.Prefers
              split <;> simp
            have some_ : ∃ s, Best p first us l.state s := ⟨_,best⟩
            rw [dite_eq_left some_]
            exact congrArg Commit.ok (some_.choose_spec.unique best)
          · cases h
      · next value =>
        cases h
        have none_ : ¬ ∃ s, Solution p first us l.state s := fun ⟨s,sol⟩ => by
          cases (solution_unique one value sol).2.1
        rw [dite_eq_right fun ⟨s,b⟩ => none_ ⟨s,b.1⟩,ite_eq_right none_]
      · cases h
    · cases h
  · next d =>
    rw [ite_eq_right d]
    dsimp only at h ⊢
    split at h
    · next bad =>
      cases h
      have := Store.untyped_sound bad
      rw [Store.update_state] at this
      rw [ite_eq_left this]
    · split at h
      · next ok =>
        cases h
        have ⟨valid,keeps⟩ := Store.valid_sound ok
        have sol : Solution p first us l.state (l.update us).state := by
          refine ⟨fun t ks => ?_,valid,keeps⟩
          have free : ¬ solved (deltas us t ks) = true := fun h => d (by
            have := h
            simp only [solved,List.any_eq_true,deltas,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at this
            obtain ⟨_,⟨u,⟨hu,rfl,rfl⟩,rfl⟩,_⟩ := this
            exact List.any_eq_true.mpr ⟨u,hu,h⟩)
          dsimp only
          rw [ite_eq_right free,Store.update_state]
          rfl
        rw [Store.update_state] at sol
        rw [ite_eq_right (not_not_intro sol.2.1.1),ite_eq_left sol]
        exact congrArg Commit.ok (Store.update_state _ _).symm
      · cases h

/- ## Records -/

/-- One call to another contract as it was observed. -/
structure Heard where
  request : Request
  /-- What others could see and enter during the call. -/
  window : Option (Store × List String) := none
  reply : Reply
  /-- The state when the call returned. -/
  store : Store

inductive Result where
  | done (store : Store) (values : List Nat) (logs : List Log)
  | fail (why : Failure)

def Result.flow : Result → Flow
  | .done l vs logs => .done ⟨l.state,vs,logs⟩
  | .fail why => .fail why

def Heard.exchange (x : Heard) : Exchange := ⟨x.request,x.reply,x.store.state⟩
def Heard.shown (x : Heard) : Option Window := x.window.map fun (l,ms) => ⟨l.state,ms⟩

/-- The flow makes exactly these calls, shows exactly these windows and ends like this. -/
def Flow.Follows : Flow → List Heard → Result → Prop
  | f, [], r => f = r.flow
  | .call q w k, x :: xs, r => q = x.request ∧ w = x.shown ∧ (k x.store.state x.reply).Follows xs r
  | _, _ :: _, _ => False

theorem Flow.Follows.after : ∀ {xs : List Heard} {f : Flow} {r : Result}, f.Follows xs r →
    f.after (xs.map Heard.exchange) = some r.flow
  | [], f, r, h => by cases f <;> exact congrArg some h
  | x :: xs, .call q w k, r, ⟨a,_,h⟩ => by
    simp only [List.map_cons,Flow.after,a,Heard.exchange,ite_true]
    exact h.after
  | _ :: _, .done _, _, h | _ :: _, .fail _, _, h | _ :: _, .stuck, _, h => by cases h

/-- What the certificate of a contract speaks about. -/
def Result.ending : Result → Ending
  | .done l vs logs => .success ⟨l.state,vs,logs⟩
  | .fail why => .failure why

theorem Flow.Follows.permits {xs : List Heard} {f : Flow} {r : Result} (h : f.Follows xs r) :
    f.Permits (xs.map Heard.exchange) r.ending := by
  have := h.after
  cases r with
  | done l vs logs => exact ⟨_,this,rfl⟩
  | fail why => exact ⟨_,_,by rw [List.take_length]; exact this,.now⟩

/-- A frame with a finite state and the rest of the record. A choice without a solution is `none`. -/
structure Seat where
  store : Store
  env : List Nat := []
  updates : List Update := []
  logs : List Log := []
  choices : List (Option Nat) := []
  calls : List Heard := []

namespace Seat

def frame (g : Seat) : Frame := ⟨g.store.state,g.env,g.updates,g.logs⟩

/-- The whole record has to be used. -/
def failed (g : Seat) (why : Failure) : Option Result :=
  if g.choices.isEmpty && g.calls.isEmpty then some (.fail why) else none

theorem failed_sound {g : Seat} {why : Failure} {r : Result} (h : g.failed why = some r) :
    (Flow.fail why).Follows g.calls r := by
  unfold failed at h
  split at h
  · next e =>
    simp only [Bool.and_eq_true,List.isEmpty_iff] at e
    cases h
    rw [e.2]
    rfl
  · cases h

end Seat

def Step.play (p : Spec) (first : Bool) (c : Ctx) (g : Seat) (next : Seat → Option Result) : Step → Option Result
  | .bind e => match g.frame.eval c e with
    | some v => next {g with env := g.env ++ [v]}
    | none => g.failed .empty
  | .choose k test => match g.choices with
    | some n :: rest =>
      if test.picks g.store.state c g.env k n then next {g with env := g.env ++ [n], choices := rest} else none
    | none :: rest => if test.never g.store.state c g.env k then {g with choices := rest}.failed .empty else none
    | [] => none
  | .require test why => match g.frame.eval c test with
    | none => g.failed .empty
    | some 0 => g.failed (why.eval p g.frame c [])
    | some _ => next g
  | .write table keys change => match g.frame.evalAll c keys, change.eval g.frame c with
    | some ks, some d => next {g with updates := g.updates ++ [⟨table,ks,d⟩]}
    | _, _ => g.failed .empty
  | .emit event es => match g.frame.evalAll c es, p.events.find? (·.name == event) with
    | some vs, some d =>
      if accepts (d.inputs.map Prod.fst) vs then next {g with logs := g.logs ++ [⟨event,vs⟩]} else g.failed .empty
    | _, _ => g.failed .empty
  | .call target sig es value trust during why =>
    match g.frame.eval c target, g.frame.evalAll c es, g.frame.eval c value with
    | some a, some vs, some v =>
      if ¬ (accepts sig.inputs vs ∧ v < 2^256) then g.failed .empty else
      let reason := why.eval p g.frame c
      let answer (g : Seat) : Reply → Option Result
        | .returned rs => if accepts sig.outputs rs then next {g with env := g.env ++ rs} else g.failed (reason [])
        | .failed said => g.failed (reason said)
      if during = [] then match g.calls with
        | x :: rest =>
          if x.request = .call a v sig vs trust ∧ x.window.isNone then answer {g with calls := rest} x.reply else none
        | [] => none
      else match g.store.commit p first g.updates with
        | some (some l) => match g.calls with
          | x :: rest => match x.window with
            | some (seen,ms) =>
              if x.request = .call a v sig vs trust ∧ l.same seen ∧ during = ms then
                answer {g with store := x.store, updates := [], calls := rest} x.reply
              else none
            | none => none
          | [] => none
        | some none => g.failed .empty
        | none => none
    | _, _, _ => g.failed .empty
  | .send target value gas during why => match g.frame.eval c target, g.frame.eval c value with
    | some a, some v =>
      if 2^256 ≤ v then g.failed .empty else
      let answer (h : Seat) : Reply → Option Result
        | .returned _ => next h
        | .failed said => h.failed (why.eval p g.frame c said)
      if during = [] then match g.calls with
        | x :: rest => if x.request = .send a v gas ∧ x.window.isNone then answer {g with calls := rest} x.reply else none
        | [] => none
      else match g.store.commit p first g.updates with
        | some (some l) => match g.calls with
          | x :: rest => match x.window with
            | some (seen,ms) =>
              if x.request = .send a v gas ∧ l.same seen ∧ during = ms then
                answer {g with store := x.store, updates := [], calls := rest} x.reply
              else none
            | none => none
          | [] => none
        | some none => g.failed .empty
        | none => none
    | _, _ => g.failed .empty
  | .create name inputs es value why => match g.frame.evalAll c es, g.frame.eval c value with
    | some vs, some v =>
      if ¬ (accepts inputs vs ∧ v < 2^256) then g.failed .empty else match g.calls with
        | x :: rest =>
          if x.request = .create name inputs vs v ∧ x.window.isNone then match x.reply with
            | .returned [a] =>
              if a ≠ 0 ∧ a < 2^160 then next {g with env := g.env ++ [a], calls := rest} else {g with calls := rest}.failed (why.eval p g.frame c [])
            | r => {g with calls := rest}.failed (why.eval p g.frame c r.said)
          else none
        | [] => none
    | _, _ => g.failed .empty

def Body.play (p : Spec) (first : Bool) (c : Ctx) :
    Body → Seat → (List Nat → Seat → Option Result) → (Seat → Option Result) → Option Result
  | .stop, g, _, next => next g
  | .ret es, g, back, _ => match g.frame.evalAll c es with
    | some vs => back vs g
    | none => g.failed .empty
  | .step _ _ s rest, g, back, next => s.play p first c g fun g => rest.play p first c g back next
  | .branch _ test yes no rest, g, back, next =>
    let join := fun g' : Seat => rest.play p first c {g' with env := g.env} back next
    match g.frame.eval c test with
    | none => g.failed .empty
    | some 0 => no.play p first c g back join
    | some _ => yes.play p first c g back join
  | .inline _ _ _ args body rest, g, back, next =>
    let after := fun vs (g' : Seat) => rest.play p first c {g' with env := g.env ++ vs} back next
    match g.frame.evalAll c args with
    | none => g.failed .empty
    | some vs => body.play p first c {g with env := vs} after (after [])

def Seat.finish (p : Spec) (first : Bool) (outputs : List Slot) (vs : List Nat) (g : Seat) : Option Result :=
  if ¬ accepts outputs vs then g.failed .empty
  else match g.store.commit p first g.updates with
    | some (some l) => if g.choices.isEmpty && g.calls.isEmpty then some (.done l vs g.logs) else none
    | some none => g.failed .empty
    | none => none

def Method.play (p : Spec) (first : Bool) (m : Method) (c : Ctx) (g : Seat) : Option Result :=
  if ¬ accepts m.inputs g.env then g.failed .empty
  else if c.value ≠ 0 ∧ m.payable = false then g.failed .empty
  else m.body.play p first c g (Seat.finish p first m.outputs) (Seat.finish p first m.outputs [])

/- ### Every accepted run is a run of the semantics -/

theorem Heard.shown_none {x : Heard} (h : x.window.isNone = true) : none = x.shown := by
  simp [Heard.shown,Option.isNone_iff_eq_none.mp h]

theorem step_play {p : Spec} {first : Bool} {c : Ctx} {st : Step} {g : Seat} {next : Seat → Option Result}
    {next' : Frame → Flow} {r : Result}
    (go : ∀ g r, next g = some r → (next' g.frame).Follows g.calls r) (h : st.play p first c g next = some r) :
    (st.run p first c g.frame next').Follows g.calls r := by
  cases st <;> unfold Step.play at h <;> unfold Step.run <;> dsimp only at h ⊢
  case bind e =>
    split at h
    · next v e => rw [e]; exact go _ _ h
    · next e => rw [e]; exact Seat.failed_sound h
  case choose k test =>
    split at h
    · next n rest _ =>
      split at h
      · next ok =>
        have hn := picks_sound ok
        have some_ : ∃ n, k.Picks (fun n => test.True g.frame.state c (g.frame.env ++ [n])) n := ⟨n,hn⟩
        rw [dite_eq_left some_]
        have : some_.choose = n := Choice.Picks.unique some_.choose_spec hn
        rw [this]
        exact go _ _ h
      · cases h
    · next rest _ =>
      split at h
      · next no =>
        have ⟨a,b⟩ := never_sound no
        rw [dite_eq_right (show ¬ ∃ n, k.Picks (fun n => test.True g.frame.state c (g.frame.env ++ [n])) n from a),
          ite_eq_right (show ¬ (k = .only ∧ ∃ n, test.True g.frame.state c (g.frame.env ++ [n])) from b)]
        exact Seat.failed_sound (g := {g with choices := rest}) h
      · cases h
    · cases h
  case require test why =>
    split at h
    · next e => rw [e]; exact Seat.failed_sound h
    · next e => rw [e]; exact Seat.failed_sound h
    · next v ne e =>
      rw [e]
      cases v with
      | zero => exact absurd rfl (ne ·)
      | succ v => exact go _ _ h
  case write =>
    split at h
    · next a b => rw [a,b]; exact go _ _ h
    · next none_ =>
      split
      · next a b => exact absurd b (none_ _ _ a)
      · exact Seat.failed_sound h
  case emit =>
    split at h
    · next a b =>
      rw [a,b]
      dsimp only
      split at h
      · next ok => rw [ite_eq_left ok]; exact go _ _ h
      · next ok => rw [ite_eq_right ok]; exact Seat.failed_sound h
    · next none_ =>
      split
      · next a b => exact absurd b (none_ _ _ a)
      · exact Seat.failed_sound h
  case send =>
    split at h
    · next a b =>
      rw [a,b]
      dsimp only
      split at h
      · next big => rw [ite_eq_left big]; exact Seat.failed_sound h
      next big =>
      rw [ite_eq_right big]
      split at h
      · next closed =>
        rw [ite_eq_left closed]
        split at h
        · next x rest calls =>
          rw [calls]
          split at h
          · next ok =>
            refine ⟨ok.1.symm,Heard.shown_none ok.2,?_⟩
            split at h
            · next e => rw [e]; exact go _ _ h
            · next e => rw [e]; exact Seat.failed_sound h
          · cases h
        · cases h
      · next closed =>
        rw [ite_eq_right closed]
        split at h
        · next l committed =>
          have := Store.commit_sound committed
          simp only [Seat.frame] at this ⊢
          rw [this]
          dsimp only
          split at h
          · next x rest calls =>
            rw [calls]
            split at h
            · next seen ms window =>
              split at h
              · next ok =>
                obtain ⟨req,same,rfl⟩ := ok
                refine ⟨req.symm,by simp [Heard.shown,window,Store.same_sound same],?_⟩
                split at h
                · next e => rw [e]; exact go _ _ h
                · next e => rw [e]; exact Seat.failed_sound h
              · cases h
            · cases h
          · cases h
        · next committed =>
          have := Store.commit_sound committed
          simp only [Seat.frame] at this ⊢
          rw [this]
          exact Seat.failed_sound h
        · cases h
    · next none_ =>
      split
      · next a b => exact absurd b (none_ _ _ a)
      · exact Seat.failed_sound h
  case create =>
    split at h
    · next a b =>
      rw [a,b]
      dsimp only
      split at h
      · next bad => rw [ite_eq_left bad]; exact Seat.failed_sound h
      · next bad =>
        rw [ite_eq_right bad]
        split at h
        · next x rest calls =>
          rw [calls]
          split at h
          · next ok =>
            refine ⟨ok.1.symm,Heard.shown_none ok.2,?_⟩
            split at h
            · next a e =>
              rw [e]
              dsimp only
              split at h
              · next lt => rw [ite_eq_left lt]; exact go _ _ h
              · next lt => rw [ite_eq_right lt]; exact Seat.failed_sound h
            · next other =>
              dsimp only
              split
              · next a e => exact absurd e (other a)
              · exact Seat.failed_sound h
          · cases h
        · cases h
    · next none_ =>
      split
      · next a b => exact absurd b (none_ _ _ a)
      · exact Seat.failed_sound h
  case call =>
    split at h
    · next e₁ e₂ e₃ =>
      rw [e₁,e₂,e₃]
      dsimp only
      split at h
      · next bad => rw [ite_eq_left bad]; exact Seat.failed_sound h
      next bad =>
      rw [ite_eq_right bad]
      split at h
      · next closed =>
        rw [ite_eq_left closed]
        split at h
        · next x rest calls =>
          rw [calls]
          split at h
          · next ok =>
            refine ⟨ok.1.symm,Heard.shown_none ok.2,?_⟩
            split at h
            · next e =>
              rw [e]
              dsimp only
              split at h
              · next good => rw [ite_eq_left good]; exact go _ _ h
              · next good => rw [ite_eq_right good]; exact Seat.failed_sound h
            · next e => rw [e]; exact Seat.failed_sound h
          · cases h
        · cases h
      · next closed =>
        rw [ite_eq_right closed]
        split at h
        · next l committed =>
          have := Store.commit_sound committed
          simp only [Seat.frame] at this ⊢
          rw [this]
          dsimp only
          split at h
          · next x rest calls =>
            rw [calls]
            split at h
            · next seen ms window =>
              split at h
              · next ok =>
                obtain ⟨req,same,rfl⟩ := ok
                refine ⟨req.symm,by simp [Heard.shown,window,Store.same_sound same],?_⟩
                split at h
                · next e =>
                  rw [e]
                  dsimp only
                  split at h
                  · next good => rw [ite_eq_left good]; exact go _ _ h
                  · next good => rw [ite_eq_right good]; exact Seat.failed_sound h
                · next e => rw [e]; exact Seat.failed_sound h
              · cases h
            · cases h
          · cases h
        · next committed =>
          have := Store.commit_sound committed
          simp only [Seat.frame] at this ⊢
          rw [this]
          exact Seat.failed_sound h
        · cases h
    · next none_ =>
      split
      · next a b c => exact absurd c (none_ _ _ _ a b)
      · exact Seat.failed_sound h

theorem body_play {p : Spec} {first : Bool} {c : Ctx} (b : Body) : ∀ {g : Seat}
    {back : List Nat → Seat → Option Result} {next : Seat → Option Result} {back' : List Nat → Frame → Flow}
    {next' : Frame → Flow} {r : Result},
    (∀ vs g r, back vs g = some r → (back' vs g.frame).Follows g.calls r) →
    (∀ g r, next g = some r → (next' g.frame).Follows g.calls r) → b.play p first c g back next = some r →
    (b.run p first c g.frame back' next').Follows g.calls r := by
  induction b with
  | stop => intro g back next back' next' r _ hn h; exact hn _ _ h
  | ret es =>
    intro g back next back' next' r hb _ h
    unfold Body.play at h
    unfold Body.run
    split at h
    · next e => rw [e]; exact hb _ _ _ h
    · next e => rw [e]; exact Seat.failed_sound h
  | step _ _ st rest ih =>
    intro g back next back' next' r hb hn h
    exact step_play (fun g r h => ih hb hn h) h
  | branch _ test yes no rest iy ino ir =>
    intro g back next back' next' r hb hn h
    unfold Body.play at h
    unfold Body.run
    dsimp only at h ⊢
    split at h
    · next e => rw [e]; exact Seat.failed_sound h
    · next e => rw [e]; exact ino hb (fun g' r h => ir (g := {g' with env := g.env}) hb hn h) h
    · next v ne e =>
      rw [e]
      cases v with
      | zero => exact absurd rfl (ne ·)
      | succ v => exact iy hb (fun g' r h => ir (g := {g' with env := g.env}) hb hn h) h
  | inline _ _ _ args body rest ib ir =>
    intro g back next back' next' r hb hn h
    unfold Body.play at h
    unfold Body.run
    dsimp only at h ⊢
    split at h
    · next e => rw [e]; exact Seat.failed_sound h
    · next vs e =>
      rw [e]
      exact ib (g := {g with env := vs}) (fun vs g' r h => ir (g := {g' with env := g.env ++ vs}) hb hn h)
        (fun g' r h => ir (g := {g' with env := g.env ++ []}) hb hn h) h

theorem method_play {p : Spec} {first : Bool} {m : Method} {c : Ctx} {l : Store} {args : List Nat}
    {choices : List (Option Nat)} {calls : List Heard} {r : Result}
    (h : m.play p first c {store := l, env := args, choices, calls} = some r) :
    (m.flow p first l.state c args).Follows calls r := by
  have ending : ∀ vs g r, Seat.finish p first m.outputs vs g = some r →
      (finish p first m.outputs vs g.frame).Follows g.calls r := by
    intro vs g r h
    unfold Seat.finish at h
    unfold finish
    split at h
    · next bad => rw [ite_eq_left bad]; exact Seat.failed_sound h
    next bad =>
    rw [ite_eq_right bad]
    split at h
    · next l committed =>
      have := Store.commit_sound committed
      simp only [Seat.frame] at this ⊢
      rw [this]
      split at h
      · next used =>
        simp only [Bool.and_eq_true,List.isEmpty_iff] at used
        cases h
        rw [used.2]
        rfl
      · cases h
    · next committed =>
      have := Store.commit_sound committed
      simp only [Seat.frame] at this ⊢
      rw [this]
      exact Seat.failed_sound h
    · cases h
  unfold Method.play at h
  unfold Method.flow
  split at h
  · next bad => rw [ite_eq_left bad]; exact Seat.failed_sound h
  next bad =>
  rw [ite_eq_right bad]
  split at h
  · next ether => rw [ite_eq_left ether]; exact Seat.failed_sound h
  next ether =>
  rw [ite_eq_right ether]
  exact body_play m.body ending (ending []) h

/-- The way into the contract. -/
inductive Door where
  | create (args : List Nat)
  | enter (input : Input)
  /-- During a call of the contract itself. -/
  | reenter (window : Option (Store × List String)) (input : Input)

structure Record where
  door : Door
  ctx : Ctx
  store : Store := []
  choices : List (Option Nat) := []
  calls : List Heard := []
  result : Result

noncomputable def Record.flow (p : Core.Spec) (x : Record) : Flow :=
  match x.door with
  | .create args => p.create x.ctx args
  | .enter i => p.enter x.store.state x.ctx i
  | .reenter w i => p.reenter (w.map fun (l,ms) => ⟨l.state,ms⟩) x.store.state x.ctx i

def Record.enter (p : Core.Spec) (x : Record) : Input → Option Result
  | .invalid => Seat.failed {store := x.store, choices := x.choices, calls := x.calls} .empty
  | .plain => match p.receive with
    | some m => m.play p false x.ctx {store := x.store, choices := x.choices, calls := x.calls}
    | none => Seat.failed {store := x.store, choices := x.choices, calls := x.calls} .empty
  | .method sig args => match p.methods.find? (·.canonical == sig) with
    | some m => m.play p false x.ctx {store := x.store, env := args, choices := x.choices, calls := x.calls}
    | none => Seat.failed {store := x.store, choices := x.choices, calls := x.calls} .empty

def Record.play (p : Core.Spec) (x : Record) : Option Result :=
  match x.door with
  | .create args => p.creation.play p true x.ctx {store := [], env := args, choices := x.choices, calls := x.calls}
  | .enter i => x.enter p i
  | .reenter w i =>
    let no := Seat.failed {store := x.store, choices := x.choices, calls := x.calls} .empty
    match w with
    | some (_,ms) => if (p.found i).any (ms.contains ·.name) then x.enter p i else no
    | none => no

def Result.same : Result → Result → Bool
  | .done l vs logs, .done l' vs' logs' => l.same l' && vs = vs' && logs = logs'
  | .fail a, .fail b => a = b
  | _, _ => false

theorem Result.same_sound {a b : Result} (h : a.same b = true) : a.flow = b.flow := by
  unfold Result.same at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [Result.flow,Store.same_sound h.1.1,h.1.2,h.2]
  · simp only [decide_eq_true_eq] at h; rw [h]
  · cases h

/-- The record is a run of the specification. -/
def Record.replays (p : Core.Spec) (x : Record) : Bool := (x.play p).any (·.same x.result)

theorem enter_play {p : Core.Spec} {x : Record} {i : Input} {r : Result} (h : x.enter p i = some r) :
    (p.enter x.store.state x.ctx i).Follows x.calls r := by
  unfold Record.enter at h
  unfold Spec.enter
  split at h
  · exact Seat.failed_sound h
  · dsimp only
    split at h
    · next e => rw [e]; exact method_play h
    · next e => rw [e]; exact Seat.failed_sound h
  · dsimp only
    split at h
    · next e => rw [e]; exact method_play h
    · next e => rw [e]; exact Seat.failed_sound h

theorem Flow.Follows.congr {a b : Result} (same : a.flow = b.flow) : ∀ {xs : List Heard} {f : Flow},
    f.Follows xs a → f.Follows xs b
  | [], f, h => by cases f <;> exact h.trans same
  | _ :: _, .call .., ⟨q,w,h⟩ => ⟨q,w,h.congr same⟩
  | _ :: _, .done _, h | _ :: _, .fail _, h | _ :: _, .stuck, h => by cases h

/-- What it means that a record was accepted. -/
theorem replays_sound {p : Core.Spec} {x : Record} (h : x.replays p = true) : (x.flow p).Follows x.calls x.result := by
  unfold Record.replays at h
  cases e : x.play p with
  | none => rw [e] at h; cases h
  | some r =>
  have same : r.same x.result = true := by rw [e] at h; exact h
  refine Flow.Follows.congr (Result.same_sound same) ?_
  unfold Record.play at e
  unfold Record.flow
  split at e
  · exact method_play e
  · exact enter_play e
  · next w i _ =>
    dsimp only at e ⊢
    unfold Spec.reenter
    split at e
    · dsimp only [Option.map_some]
      split at e
      · next ok => rw [ite_eq_left ok]; exact enter_play e
      · next ok => rw [ite_eq_right ok]; exact Seat.failed_sound e
    · exact Seat.failed_sound e

end Hence.Core.Spec
