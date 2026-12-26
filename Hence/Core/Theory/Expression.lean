import Hence.Core.Spec.Meaning

/-!
Expressions as a reader of a theorem expects them. `Expr.eval` gives a number or
nothing. Here an expression has always a number, `Val`, and a condition, `Def`,
under which `eval` has this number. A condition of the source becomes a
proposition, `Cond`, with `∧`, `∨` and `¬` where the source has them.
-/
namespace Hence.Core.Spec

def Op.val : Op → Nat → Nat → Nat
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .pow, x, y => x ^ y
  | .eq, x, y => if x = y then 1 else 0
  | .lt, x, y => if x < y then 1 else 0
  | .le, x, y => if x ≤ y then 1 else 0

/-- When an operation has a value. -/
def Op.Def : Op → Nat → Nat → Prop
  | .sub, x, y => y ≤ x
  | .div, _, y | .mod, _, y => y ≠ 0
  | _, _, _ => True

theorem Op.apply_val (o : Op) (x y n : Nat) : o.apply x y = some n ↔ o.Def x y ∧ n = o.val x y := by
  cases o <;> simp only [Op.apply,Op.Def,Op.val,Option.some.injEq,true_and]
  case sub => split <;> simp_all [eq_comm]; omega
  case div => split <;> simp_all [eq_comm]
  case mod => split <;> simp_all [eq_comm]
  all_goals exact eq_comm

mutual
def Expr.val (s : State) (c : Ctx) (env : List Nat) : Expr → Nat
  | .lit n => n
  | .var i => env[i]?.getD 0
  | .ctx a => c.get a
  | .read t keys => s t (vals s c env keys)
  | .op o x y => o.val (x.val s c env) (y.val s c env)
  | .ite p x y => if p.val s c env = 0 then y.val s c env else x.val s c env
def vals (s : State) (c : Ctx) (env : List Nat) : List Expr → List Nat
  | [] => []
  | e :: es => e.val s c env :: vals s c env es
end

/-- The number is not zero. The first three forms of a choice are `not`, `and` and `or`. -/
def Expr.Cond (s : State) (c : Ctx) (env : List Nat) : Expr → Prop
  | .lit n => n ≠ 0
  | .var i => env[i]?.getD 0 ≠ 0
  | .ctx a => c.get a ≠ 0
  | .read t keys => s t (vals s c env keys) ≠ 0
  | .op .eq x y => x.val s c env = y.val s c env
  | .op .lt x y => x.val s c env < y.val s c env
  | .op .le x y => x.val s c env ≤ y.val s c env
  | .op o x y => o.val (x.val s c env) (y.val s c env) ≠ 0
  | .ite p x y =>
    if x = .lit 0 ∧ y = .lit 1 then ¬ p.Cond s c env
    else if y = .lit 0 then p.Cond s c env ∧ x.Cond s c env
    else if x = .lit 1 then p.Cond s c env ∨ y.Cond s c env
    else p.Cond s c env ∧ x.Cond s c env ∨ ¬ p.Cond s c env ∧ y.Cond s c env

mutual
/-- Every part that is needed has a value. -/
def Expr.Def (s : State) (c : Ctx) (env : List Nat) : Expr → Prop
  | .lit _ | .ctx _ => True
  | .var i => i < env.length
  | .read _ keys => Defs s c env keys
  | .op o x y => x.Def s c env ∧ y.Def s c env ∧ o.Def (x.val s c env) (y.val s c env)
  | .ite p x y => p.Def s c env ∧ (p.Cond s c env → x.Def s c env) ∧ (¬ p.Cond s c env → y.Def s c env)
def Defs (s : State) (c : Ctx) (env : List Nat) : List Expr → Prop
  | [] => True
  | e :: es => e.Def s c env ∧ Defs s c env es
end

variable {s : State} {c : Ctx} {env : List Nat}

theorem Expr.cond_val : ∀ e : Expr, e.Cond s c env ↔ e.val s c env ≠ 0
  | .lit _ | .var _ | .ctx _ | .read .. => by simp only [Expr.Cond,Expr.val]
  | .op o x y => by
    cases o <;> simp only [Expr.Cond,Expr.val,Op.val] <;> split <;> simp_all
  | .ite p x y => by
    have hp := p.cond_val
    have hx := x.cond_val
    have hy := y.cond_val
    rw [Expr.Cond,Expr.val]
    split
    · next h => rw [h.1,h.2,hp]; simp only [Expr.val]; split <;> simp_all
    split
    · next h => rw [h,hp,hx]; simp only [Expr.val]; split <;> simp_all
    split
    · next h => rw [h,hp,hy]; simp only [Expr.val]; split <;> simp_all
    · rw [hp,hx,hy]; split <;> simp_all

open Classical in
/-- How a choice between two numbers is read. -/
theorem Expr.val_ite (p x y : Expr) :
    (Expr.ite p x y).val s c env = if p.Cond s c env then x.val s c env else y.val s c env := by
  rw [Expr.val]
  by_cases h : p.val s c env = 0 <;> simp [p.cond_val,h]

mutual
theorem Expr.eval_val : ∀ (e : Expr) (n : Nat), e.eval s c env = some n ↔ e.Def s c env ∧ n = e.val s c env
  | .lit m, n | .ctx m, n => by simp [Expr.eval,Expr.Def,Expr.val,eq_comm]
  | .var i, n => by
    simp only [Expr.eval,Expr.Def,Expr.val]
    by_cases h : i < env.length <;> simp [h,eq_comm]
  | .read t keys, n => by
    have := fun ns => evalAll_vals keys ns
    simp only [Expr.eval,Expr.Def,Expr.val,Option.bind_eq_bind,Option.bind_eq_some_iff,this]
    constructor
    · rintro ⟨ns,⟨a,rfl⟩,h⟩; exact ⟨a,(Option.some.inj h).symm⟩
    · rintro ⟨a,rfl⟩; exact ⟨_,⟨a,rfl⟩,rfl⟩
  | .op o x y, n => by
    simp only [Expr.eval,Expr.Def,Expr.val,Option.bind_eq_bind,Option.bind_eq_some_iff,x.eval_val,y.eval_val,Op.apply_val]
    constructor
    · rintro ⟨a,⟨da,rfl⟩,b,⟨db,rfl⟩,h⟩; exact ⟨⟨da,db,h.1⟩,h.2⟩
    · rintro ⟨⟨da,db,h⟩,e⟩; exact ⟨_,⟨da,rfl⟩,_,⟨db,rfl⟩,h,e⟩
  | .ite p x y, n => by
    simp only [Expr.eval,Expr.Def,Expr.val,Option.bind_eq_bind,Option.bind_eq_some_iff,p.eval_val]
    constructor
    · rintro ⟨a,⟨da,rfl⟩,h⟩
      split at h
      · next z =>
        have no : ¬ p.Cond s c env := fun q => p.cond_val.mp q z
        obtain ⟨d,e⟩ := (y.eval_val n).mp h
        exact ⟨⟨da,fun q => (no q).elim,fun _ => d⟩,by simp [z,e]⟩
      · next z =>
        have yes : p.Cond s c env := p.cond_val.mpr z
        obtain ⟨d,e⟩ := (x.eval_val n).mp h
        exact ⟨⟨da,fun _ => d,fun q => (q yes).elim⟩,by simp [z,e]⟩
    · rintro ⟨⟨da,dx,dy⟩,e⟩
      refine ⟨_,⟨da,rfl⟩,?_⟩
      by_cases q : p.Cond s c env
      · rw [ite_eq_right (p.cond_val.mp q)]
        exact (x.eval_val n).mpr ⟨dx q,by simpa [p.cond_val.mp q] using e⟩
      · have z : p.val s c env = 0 := Classical.not_not.mp fun z => q (p.cond_val.mpr z)
        rw [ite_eq_left z]
        exact (y.eval_val n).mpr ⟨dy q,by simpa [z] using e⟩
theorem evalAll_vals : ∀ (es : List Expr) (ns : List Nat), evalAll s c env es = some ns ↔ Defs s c env es ∧ ns = vals s c env es
  | [], ns => by simp [evalAll,Defs,vals,eq_comm]
  | e :: es, ns => by
    simp only [evalAll,Defs,vals,Option.bind_eq_bind,Option.bind_eq_some_iff,e.eval_val,evalAll_vals es,Option.pure_def,
      Option.some.injEq]
    constructor
    · rintro ⟨a,⟨da,rfl⟩,b,⟨db,rfl⟩,h⟩; exact ⟨⟨da,db⟩,h.symm⟩
    · rintro ⟨⟨da,db⟩,h⟩; exact ⟨_,⟨da,rfl⟩,_,⟨db,rfl⟩,h.symm⟩
end

/-- The expression can only be zero or one. Every condition of a source is of this kind. -/
def Expr.flag : Expr → Bool
  | .lit n => n ≤ 1
  | .op o _ _ => o == .eq || o == .lt || o == .le
  | .ite _ x y => x.flag && y.flag
  | _ => false

theorem Expr.flag_le : ∀ e : Expr, e.flag = true → e.val s c env ≤ 1
  | .lit n, h => by simpa [Expr.flag,Expr.val] using h
  | .op o x y, h => by cases o <;> simp [Expr.flag] at h <;> simp only [Expr.val,Op.val] <;> split <;> omega
  | .ite p x y, h => by
    simp only [Expr.flag,Bool.and_eq_true] at h
    rw [Expr.val]; split
    · exact y.flag_le h.2
    · exact x.flag_le h.1
  | .var _, h | .ctx _, h | .read .., h => by simp [Expr.flag] at h

/-- What the condition of an invariant or of a choice says. -/
def Expr.Says (s : State) (c : Ctx) (env : List Nat) (e : Expr) : Prop :=
  e.Def s c env ∧ if e.flag then e.Cond s c env else e.val s c env = 1

theorem Expr.true_says {e : Expr} : e.True s c env ↔ e.Says s c env := by
  rw [Expr.True,e.eval_val,Expr.Says]
  refine and_congr_right fun _ => ?_
  split
  · next h => rw [e.cond_val]; have := e.flag_le (s := s) (c := c) (env := env) h; omega
  · exact eq_comm

/-- What a requirement says. -/
theorem Expr.yes_says {e : Expr} : (∃ v, e.eval s c env = some v ∧ v ≠ 0) ↔ e.Def s c env ∧ e.Cond s c env := by
  simp only [e.eval_val,e.cond_val]
  exact ⟨fun ⟨_,⟨d,h⟩,n⟩ => ⟨d,h ▸ n⟩,fun ⟨d,n⟩ => ⟨_,⟨d,rfl⟩,n⟩⟩

end Hence.Core.Spec
