import Hence.Core.Spec.Sum

/-! A table without keys whose value an invariant states in terms of others, as `free + reserved + fees == 10000`
does for each of the three. Its value needs no place of its own in the storage. -/
namespace Hence.Core.Spec

/-- Every table that the expression reads is one of these and has no keys. -/
def Expr.among (ok : String → Bool) : Expr → Bool
  | .lit _ | .var _ | .ctx _ => true
  | .read T keys => ok T && keys.isEmpty
  | .op _ x y => x.among ok && y.among ok
  | .ite x y z => x.among ok && y.among ok && z.among ok

theorem among_eval {ok : String → Bool} {s u : State} (c : Ctx) (env : List Nat) (same : ∀ T, ok T = true → s T [] = u T []) :
    ∀ e : Expr, e.among ok = true → e.eval s c env = e.eval u c env
  | .lit _, _ | .var _, _ | .ctx _, _ => rfl
  | .read T keys, h => by
    simp only [Expr.among,Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨h,rfl⟩ := h
    simp only [Expr.eval,evalAll,Option.pure_def,Option.bind_eq_bind,Option.bind_some,same T h]
  | .op _ x y, h => by
    simp only [Expr.among,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,among_eval c env same x h.1,among_eval c env same y h.2]
  | .ite x y z, h => by
    simp only [Expr.among,Bool.and_eq_true] at h
    rw [Expr.eval,Expr.eval,among_eval c env same x h.1.1,among_eval c env same y h.1.2,among_eval c env same z h.2]

/-- By how much the expression grows with the table `t`. The rest of it depends on nothing but the tables in `ok`. -/
def Expr.slope (t : String) (ok : String → Bool) : Expr → Option Int
  | .read T keys => if T = t ∧ keys.isEmpty then some 1 else if (Expr.read T keys).among ok then some 0 else none
  | .op .add x y => do return (← x.slope t ok) + (← y.slope t ok)
  | .op .sub x y => do return (← x.slope t ok) - (← y.slope t ok)
  | e => if e.among ok then some 0 else none

theorem slope_flat {t : String} {ok : String → Bool} {s u : State} (c : Ctx) (env : List Nat)
    (same : ∀ T, ok T = true → s T [] = u T []) {e : Expr} {k : Int} {a b : Nat}
    (h : (if e.among ok then some 0 else none) = some k) (x : e.eval s c env = some a) (y : e.eval u c env = some b) :
    (a : Int) - k * s t [] = b - k * u t [] := by
  split at h <;> cases h
  next flat =>
  rw [among_eval c env same e flat,y] at x
  cases x; omega

theorem slope_eval {t : String} {ok : String → Bool} {s u : State} (c : Ctx) (env : List Nat)
    (same : ∀ T, ok T = true → s T [] = u T []) : ∀ (e : Expr) {k : Int} {a b : Nat},
    e.slope t ok = some k → e.eval s c env = some a → e.eval u c env = some b →
    (a : Int) - k * s t [] = b - k * u t []
  | .read T keys, k, a, b, h, x, y => by
    rw [Expr.slope] at h
    split at h
    · next is =>
      cases h
      obtain ⟨rfl,none_⟩ := is
      rw [List.isEmpty_iff.mp none_] at x y
      simp only [Expr.eval,evalAll,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Option.some.injEq] at x y
      omega
    · exact slope_flat c env same h x y
  | .op .add x y, k, a, b, h, p, q => by
    simp only [Expr.slope,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨i,hi,j,hj,rfl⟩ := h
    simp only [Expr.eval,Op.apply,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at p q
    obtain ⟨a,ha,a',ha',rfl⟩ := p
    obtain ⟨b,hb,b',hb',rfl⟩ := q
    have one := slope_eval c env same x hi ha hb
    have two := slope_eval c env same y hj ha' hb'
    rw [Int.add_mul,Int.add_mul]; omega
  | .op .sub x y, k, a, b, h, p, q => by
    simp only [Expr.slope,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨i,hi,j,hj,rfl⟩ := h
    simp only [Expr.eval,Op.apply,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
      Option.some.injEq] at p q
    obtain ⟨a,ha,a',ha',le,rfl⟩ := p
    obtain ⟨b,hb,b',hb',le',rfl⟩ := q
    have one := slope_eval c env same x hi ha hb
    have two := slope_eval c env same y hj ha' hb'
    rw [Int.sub_mul,Int.sub_mul]; omega
  | .lit _, _, _, _, h, x, y | .var _, _, _, _, h, x, y | .ctx _, _, _, _, h, x, y | .ite _ _ _, _, _, _, h, x, y
  | .op .mul _ _, _, _, _, h, x, y | .op .div _ _, _, _, _, h, x, y | .op .mod _ _, _, _, _, h, x, y
  | .op .pow _ _, _, _, _, h, x, y | .op .eq _ _, _, _, _, h, x, y | .op .lt _ _, _, _, _, h, x, y
  | .op .le _ _, _, _, _, h, x, y => slope_flat c env same h x y

/-- An equation of the tables in `ok` and the value of `t`, in which that value does not cancel. A conjunction has one if
a part of it is one. -/
def Expr.fixes (t : String) (ok : String → Bool) : Expr → Bool
  | .op .eq x y => match x.slope t ok, y.slope t ok with
    | some a, some b => a ≠ b
    | _, _ => false
  | .ite x y (.lit 0) => x.fixes t ok || y.fixes t ok
  | _ => false

def Rule.fixes (t : String) (ok : String → Bool) : Rule → Bool
  | .holds e => e.fixes t ok
  | _ => false

/-- A conjunction is written as a choice whose other case is zero. Its first part is known not to be zero. -/
def Expr.Nonzero (s : State) (e : Expr) : Prop := ∃ n, e.eval s nobody [] = some n ∧ n ≠ 0

theorem both_nonzero {s : State} {x y : Expr} (h : (Expr.ite x y (.lit 0)).Nonzero s) : x.Nonzero s ∧ y.Nonzero s := by
  obtain ⟨m,h,some_⟩ := h
  simp only [Expr.eval,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨n,hn,h⟩ := h
  split at h
  · cases h; exact absurd rfl some_
  · next no => exact ⟨⟨n,hn,no⟩,m,h,some_⟩

theorem nonzero_fixes_same {t : String} {ok : String → Bool} {s u : State} (same : ∀ T, ok T = true → s T [] = u T []) (e : Expr)
    (fixes : e.fixes t ok = true) (hs : e.Nonzero s) (hu : e.Nonzero u) : s t [] = u t [] := by
  fun_induction Expr.fixes t ok e with
  | case1 x y a b hb ha =>
    have ne : a ≠ b := by simpa using fixes
    simp only [Expr.Nonzero,Expr.eval,Op.apply,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at hs hu
    obtain ⟨_,⟨p,hp,q,hq,rfl⟩,e⟩ := hs
    obtain ⟨_,⟨p',hp',q',hq',rfl⟩,e'⟩ := hu
    have e : p = q := by split at e <;> simp_all
    have e' : p' = q' := by split at e' <;> simp_all
    subst e e'
    have one := slope_eval nobody [] same x ha hp hp'
    have two := slope_eval nobody [] same y hb hq hq'
    have : (a - b) * ((s t [] : Int) - u t []) = 0 := by
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  | case2 => cases fixes
  | case3 x y left right =>
    rcases (Bool.or_eq_true _ _).mp fixes with h | h
    · exact left h (both_nonzero hs).1 (both_nonzero hu).1
    · exact right h (both_nonzero hs).2 (both_nonzero hu).2
  | case4 => cases fixes

/-- Two states that keep the rule and agree in the other tables agree in this one. -/
theorem fixes_same {t : String} {ok : String → Bool} {s u : State} (same : ∀ T, ok T = true → s T [] = u T []) {r : Rule}
    (fixes : r.fixes t ok = true) (hs : r.Holds s) (hu : r.Holds u) : s t [] = u t [] := by
  unfold Rule.fixes at fixes
  split at fixes
  · next e => exact nonzero_fixes_same same e fixes ⟨1,hs,by decide⟩ ⟨1,hu,by decide⟩
  · cases fixes

/-- The rule says that the sum of a whole table is an expression in which the value of `t` does not cancel. The rest of it depends
on the tables in `ok` alone, and `whole` says that the entries of the summed table are known for all keys of these types. -/
def Rule.summed (t : String) (ok : String → Bool) (whole : String → List Ty → Bool) (r : Rule) : Bool :=
  match r.whole? with
  | some (T,types,total) => T != t && whole T types && (total.slope t ok).any (· ≠ 0)
  | none => false

/-- Two states that keep the rule and agree in the summed table and in the other tables agree in this one. -/
theorem sums_same {t : String} {ok : String → Bool} {whole : String → List Ty → Bool} {s u : State}
    (same : ∀ T, ok T = true → s T [] = u T [])
    (entries : ∀ T types, whole T types = true → ∀ ks, keysFit types ks → s T ks = u T ks) {r : Rule}
    (sums : r.summed t ok whole = true) (hs : r.Holds s) (hu : r.Holds u) : s t [] = u t [] := by
  unfold Rule.summed at sums
  split at sums
  · next T types total eq =>
    rw [Rule.whole?_eq eq] at hs hu
    simp only [Bool.and_eq_true] at sums
    obtain ⟨⟨_,known⟩,grows⟩ := sums
    obtain ⟨k,slope,some_⟩ := (Option.any_eq_true _ _).mp grows
    obtain ⟨n,en,an⟩ := Rule.whole_holds.mp hs
    obtain ⟨m,em,am⟩ := Rule.whole_holds.mp hu
    have e : n = m := (Total.adds an).unique ((Total.adds am).congr (entries T types known))
    subst e
    have one := slope_eval nobody [] same total slope en em
    have : k * ((s t [] : Int) - u t []) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp this with h | h
    · simp [h] at some_
    · omega
  · cases sums

/-! The value itself, from the same equation. Nothing relies on it: a proof that uses a wrong one fails. -/

/-- The parts of a sum with their signs. -/
def Expr.signed (sign : Bool) : Expr → List (Bool × Expr)
  | .op .add x y => x.signed sign ++ y.signed sign
  | .op .sub x y => x.signed sign ++ y.signed !sign
  | e => [(sign,e)]

def Expr.total : List Expr → Expr
  | [] => .lit 0
  | e :: es => es.foldl (.op .add) e

/-- What `t` has to be, if it is one part of the equation or of one in a conjunction. -/
def Expr.solve (t : String) : Expr → Option Expr
  | .op .eq x y =>
    let parts := x.signed true ++ y.signed false
    match parts.filter fun p => p.2.same (.read t []) with
    | [(sign,_)] =>
      let side := fun b => Expr.total ((parts.filter fun p => p.1 == b && !p.2.same (.read t [])).map (·.2))
      some (if parts.any fun p => p.1 == sign && !p.2.same (.read t []) then .op .sub (side !sign) (side sign) else side !sign)
    | _ => none
  | .ite x y (.lit 0) => x.solve t <|> y.solve t
  | _ => none

/-- In the answer for the sum of a table, a read of this table without keys stands for that sum. -/
def Rule.solve (t : String) : Rule → Option Expr
  | .holds e => e.solve t
  | r => r.whole?.bind fun (T,_,total) => (Expr.op .eq total (.read T [])).solve t

end Hence.Core.Spec
