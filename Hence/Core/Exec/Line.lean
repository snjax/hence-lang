import Hence.Core.Exec.Refuse

/-! The least and the greatest solution of a linear inequality with the unknown on both sides.

The rules next to `Spec.choice` know `n * a ≤ b` and `b ≤ n * a`. Here both sides may be any sums and
products in which the unknown stands at most once in each product, such as `b * (c * x + d * n) ≤ d * n * y`.
They are brought into the form `A + n * B ≤ D + n * C`, and its solution is one quotient. -/
namespace Hence.Core
namespace Spec
variable {A B C D : Nat} {P : Nat → Prop}

theorem line_const (e n : Nat) : e = e + n * 0 := rfl
theorem line_var (n : Nat) : n = 0 + n * 1 := by omega
theorem line_add {a b n : Nat} (h : a = A + n * B) (k : b = C + n * D) : a + b = (A + C) + n * (B + D) := by
  rw [h,k,Nat.mul_add]; omega
theorem line_mul {a n : Nat} (c : Nat) (h : a = A + n * B) : a * c = A * c + n * (B * c) := by
  rw [h,Nat.add_mul,Nat.mul_assoc]
theorem line_mul' {a n : Nat} (c : Nat) (h : a = A + n * B) : c * a = c * A + n * (c * B) := by
  rw [h,Nat.mul_add,Nat.mul_left_comm]
theorem line_eq {a n A' B' : Nat} (h : a = A + n * B) (i : A = A') (j : B = B') : a = A' + n * B' := i ▸ j ▸ h
theorem line_le {a b n : Nat} (h : a = A + n * B) (k : b = D + n * C) : a ≤ b ↔ A + n * B ≤ D + n * C := by rw [h,k]

/-- The unknown on one side, if its factor is greater there. -/
theorem line_up {n : Nat} (h : B < C) : A + n * B ≤ D + n * C ↔ A - D ≤ n * (C - B) := by
  have := Nat.mul_le_mul_left n (Nat.le_of_lt h)
  rw [Nat.mul_sub]; omega

theorem line_none {n : Nat} (h : ¬ A ≤ D) (k : ¬ B < C) : ¬ A + n * B ≤ D + n * C := by
  have := Nat.mul_le_mul_left n (Nat.le_of_not_lt k); omega

theorem picks_min_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (n : Nat) : Choice.least.Picks P n ↔
    (¬ A ≤ D → B < C) ∧ n = if A ≤ D then 0 else 1 + (A - D - 1) / (C - B) := by
  by_cases a : A ≤ D
  · have picks : Choice.least.Picks P 0 := ⟨(h 0).mpr (by omega),fun _ _ => Nat.zero_le _⟩
    rw [ite_eq_left a]
    exact ⟨fun k => ⟨fun x => absurd a x,k.unique picks⟩,fun k => k.2 ▸ picks⟩
  · rw [ite_eq_right a]
    by_cases b : B < C
    · have picks : Choice.least.Picks P (1 + (A - D - 1) / (C - B)) := by
        have e := ((picks_min_mul (C - B) (A - D) _).mpr ⟨fun _ => by omega,rfl⟩)
        rw [ite_eq_right (show ¬ A - D = 0 by omega)] at e
        exact ⟨(h _).mpr ((line_up b).mpr e.1),fun m k => e.2 m ((line_up b).mp ((h m).mp k))⟩
      exact ⟨fun k => ⟨fun _ => b,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · exact ⟨fun k => absurd ((h n).mp k.1) (line_none a b),fun k => absurd (k.1 a) b⟩

theorem picks_max_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (n : Nat) : Choice.greatest.Picks P n ↔
    (C < B ∧ A ≤ D) ∧ n = (D - A) / (B - C) := by
  by_cases b : C < B
  · have e (m : Nat) : P m ↔ A ≤ D ∧ m * (B - C) ≤ D - A := by
      have := Nat.mul_le_mul_left m (Nat.le_of_lt b)
      rw [h,Nat.mul_sub]; omega
    by_cases a : A ≤ D
    · have f := (picks_max_mul (B - C) (D - A) ((D - A) / (B - C))).mpr ⟨by omega,rfl⟩
      have picks : Choice.greatest.Picks P ((D - A) / (B - C)) :=
        ⟨(e _).mpr ⟨a,f.1⟩,fun m k => f.2 m ((e m).mp k).2⟩
      exact ⟨fun k => ⟨⟨b,a⟩,k.unique picks⟩,fun k => k.2 ▸ picks⟩
    · exact ⟨fun k => absurd ((e n).mp k.1).1 a,fun k => absurd k.1.2 a⟩
  · refine ⟨fun k => ?_,fun k => absurd k.1.1 b⟩
    have := k.2 (n+1) ((h _).mpr (by
      have := (h n).mp k.1
      rw [Nat.add_mul,Nat.add_mul]; omega))
    omega

theorem min_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (next : Nat → Flow) : choice .least P next =
    if ¬ A ≤ D → B < C then named (if A ≤ D then 0 else 1 + (A - D - 1) / (C - B)) next else .fail .empty := by
  split
  · next k => exact choice_eq ((picks_min_line h _).mpr ⟨k,rfl⟩)
  · next k => exact choice_none (fun n x => k ((picks_min_line h n).mp x).1) (by decide)

theorem max_line (h : ∀ n, P n ↔ A + n * B ≤ D + n * C) (next : Nat → Flow) : choice .greatest P next =
    if C < B ∧ A ≤ D then named ((D - A) / (B - C)) next else .fail .empty := by
  split
  · next k => exact choice_eq ((picks_max_line h _).mpr ⟨k,rfl⟩)
  · next k => exact choice_none (fun n x => k ((picks_max_line h n).mp x).1) (by decide)

/-! A difference in the condition adds that it is not below zero, and this says nothing about the unknown. -/

theorem picks_side {c : Prop} {Q : Nat → Prop} (kind : Choice) (h : ∀ n, P n ↔ c ∧ Q n) (n : Nat) :
    kind.Picks P n ↔ c ∧ kind.Picks Q n := by
  have same (k : c) : P = Q := funext fun m => propext ((h m).trans ⟨And.right,fun q => ⟨k,q⟩⟩)
  constructor
  · intro p
    have k : c := by cases kind <;> exact ((h n).mp p.1).1
    exact ⟨k,same k ▸ p⟩
  · intro ⟨k,q⟩; exact (same k).symm ▸ q

theorem choice_side {c : Prop} [Decidable c] {Q : Nat → Prop} (kind : Choice) (one : kind ≠ .only) (h : ∀ n, P n ↔ c ∧ Q n)
    (next : Nat → Flow) : choice kind P next = if c then choice kind Q next else .fail .empty := by
  split
  · next k => rw [show P = Q from funext fun m => propext ((h m).trans ⟨And.right,fun q => ⟨k,q⟩⟩)]
  · next k => exact choice_none (fun n x => k ((picks_side kind h n).mp x).1) one

namespace Line
open Lean Meta

/-- A sum without zeros, with the proof that it is `a + b`. -/
def sum (a b : Lean.Expr) : Lean.Expr × Option Lean.Expr :=
  if a == mkNatLit 0 then (b,some (mkApp (mkConst ``Nat.zero_add) b))
  else if b == mkNatLit 0 then (a,some (mkApp (mkConst ``Nat.add_zero) a))
  else (mkNatAdd a b,none)

/-- A product without zeros and ones, with the proof that it is `a * b`. -/
def product (a b : Lean.Expr) : Lean.Expr × Option Lean.Expr :=
  if a == mkNatLit 0 then (a,some (mkApp (mkConst ``Nat.zero_mul) b))
  else if b == mkNatLit 0 then (b,some (mkApp (mkConst ``Nat.mul_zero) a))
  else if a == mkNatLit 1 then (b,some (mkApp (mkConst ``Nat.one_mul) b))
  else if b == mkNatLit 1 then (a,some (mkApp (mkConst ``Nat.mul_one) a))
  else (mkNatMul a b,none)

/-- A number `e = A + n * B` with its parts and the proof. -/
structure Split where
  e : Lean.Expr
  A : Lean.Expr
  B : Lean.Expr
  proof : Lean.Expr

/-- `s` with shorter parts. -/
def Split.tidy (s : Split) (n : Lean.Expr) (A B : Lean.Expr × Option Lean.Expr) : MetaM Split := do
  if A.2.isNone && B.2.isNone then return s
  let part (old : Lean.Expr) (new : Lean.Expr × Option Lean.Expr) : MetaM Lean.Expr :=
    match new.2 with | some h => pure h | none => mkEqRefl old
  return {s with
    A := A.1, B := B.1
    proof := mkAppN (mkConst ``line_eq) #[s.A,s.B,s.e,n,A.1,B.1,s.proof,← part s.A A,← part s.B B]}

/-- `e` as `A + n * B`, if `n` stands at most once in each product. The proof has all its arguments: the
numbers can be words of the calldata, and a unifier that compares them with a literal would unfold them. -/
partial def split (n e : Lean.Expr) : MetaM (Option Split) := do
  let zero := mkNatLit 0
  unless n.occurs e do return some ⟨e,e,zero,mkApp2 (mkConst ``line_const) e n⟩
  if e == n then return some ⟨e,zero,mkNatLit 1,mkApp (mkConst ``line_var) n⟩
  let #[_,_,_,_,a,b] := e.getAppArgs | return none
  if e.isAppOf ``HAdd.hAdd then
    let (some x,some y) := (← split n a,← split n b) | return none
    let s : Split := ⟨e,mkNatAdd x.A y.A,mkNatAdd x.B y.B,
      mkAppN (mkConst ``line_add) #[x.A,x.B,y.A,y.B,a,b,n,x.proof,y.proof]⟩
    return some (← s.tidy n (sum x.A y.A) (sum x.B y.B))
  if e.isAppOf ``HMul.hMul then
    if !n.occurs b then
      let some x ← split n a | return none
      let s : Split := ⟨e,mkNatMul x.A b,mkNatMul x.B b,mkAppN (mkConst ``line_mul) #[x.A,x.B,a,n,b,x.proof]⟩
      return some (← s.tidy n (product x.A b) (product x.B b))
    if !n.occurs a then
      let some x ← split n b | return none
      let s : Split := ⟨e,mkNatMul a x.A,mkNatMul a x.B,mkAppN (mkConst ``line_mul') #[x.A,x.B,b,n,a,x.proof]⟩
      return some (← s.tidy n (product a x.A) (product a x.B))
  return none

/-- `A`, `B`, `C`, `D` and the proof of `∀ n, P n ↔ A + n * B ≤ D + n * C`. -/
def line? (P : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let p := (P.beta #[n]).headBeta
    let (l,r) ← match p.getAppFnArgs with
      | (``LE.le,#[.const ``Nat [],_,l,r]) => pure (l,r)
      | (``GE.ge,#[.const ``Nat [],_,r,l]) => pure (l,r)
      | (``LT.lt,#[.const ``Nat [],_,l,r]) => pure (mkNatAdd l (mkNatLit 1),r)
      | (``GT.gt,#[.const ``Nat [],_,r,l]) => pure (mkNatAdd l (mkNatLit 1),r)
      | _ => return none
    let (some x,some y) := (← split n l,← split n r) | return none
    let form := mkNatLE (mkNatAdd x.A (mkNatMul n x.B)) (mkNatAdd y.A (mkNatMul n y.B))
    let h := mkAppN (mkConst ``line_le) #[x.A,x.B,y.B,y.A,l,r,n,x.proof,y.proof]
    return some #[x.A,x.B,y.B,y.A,← mkLambdaFVars #[n] (← mkExpectedTypeHint h (mkIff p form))]

/-- `c`, `Q` and the proof of `∀ n, P n ↔ c ∧ Q n`, where `c` does not speak about the unknown. -/
def side? (P : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let p := (P.beta #[n]).headBeta
    let .app (.app (.const ``And _) a) b := p | return none
    if !n.occurs a then return some (a,← mkLambdaFVars #[n] b,← mkLambdaFVars #[n] (mkApp (mkConst ``Iff.refl) p))
    if !n.occurs b then return some (b,← mkLambdaFVars #[n] a,← mkLambdaFVars #[n] (mkApp2 (mkConst ``and_comm) a b))
    return none

/-- Whether an inequality is left without such conditions. -/
partial def lined (P : Lean.Expr) : MetaM Bool := do
  if (← line? P).isSome then return true
  let some (_,Q,_) ← side? P | return false
  lined Q

/-- Rewrites with `rule`, the theorem about the least or the greatest solution. -/
def solve (kind P : Lean.Expr) (least greatest : Name) (last : Lean.Expr) : SimpM Simp.Step := do
  let some rule := if kind.isConstOf ``Choice.least then some least
    else if kind.isConstOf ``Choice.greatest then some greatest else none | return .continue
  let P ← instantiateMVars P
  let some #[A,B,C,D,h] ← line? P | do
    let some (c,Q,h) ← side? P | return .continue
    unless ← lined Q do return .continue
    let proof ← if rule == ``min_line || rule == ``max_line then
        mkAppOptM ``choice_side #[P,c,none,Q,kind,← mkDecideProof (← mkAppM ``Ne #[kind,mkConst ``Choice.only]),h,last]
      else mkPropExt (mkAppN (mkConst ``picks_side) #[P,c,Q,kind,h,last])
    let some (_,_,e) := (← instantiateMVars (← inferType proof)).eq? | return .continue
    return .visit {expr := e, proof? := some proof}
  let proof := mkAppN (mkConst rule) #[A,B,C,D,P,h,last]
  let type ← instantiateMVars (← inferType proof)
  if let some (_,_,e) := type.eq? then return .visit {expr := e, proof? := some proof}
  let some (_,e) := type.iff? | return .continue
  return .visit {expr := e, proof? := some (← mkPropExt proof)}
end Line

open Lean Meta in
simproc_decl line_choice (choice _ _ _) := fun e => do
  let #[kind,P,next] := e.getAppArgs | return .continue
  Line.solve kind P ``min_line ``max_line next

open Lean Meta in
simproc_decl line_picks (Choice.Picks _ _ _) := fun e => do
  let #[kind,P,n] := e.getAppArgs | return .continue
  Line.solve kind P ``picks_min_line ``picks_max_line n

example (x y b : Nat) (next : Nat → Flow) (hx : 0 < x) (hb : 0 < b) (h : 997 * b < 997 * y) :
    choice .least (fun n => b * (1000 * x + 997 * n) ≤ 997 * n * y) next =
      named (1 + (b * (1000 * x) - 1) / (997 * y - b * 997)) next := by
  have : b * (1000 * x) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp only [line_choice]
  simp_all [Nat.mul_comm b 997]

-- the unknown of a share that rounds up, behind the difference of two results
example (x a b : Nat) (next : Nat → Flow) (h : b ≤ a) (pos : 0 < x * (a - b)) (less : 0 < a) :
    choice .least (fun n => b ≤ a ∧ x * (a - b) ≤ n * a) next = named (1 + (x * (a - b) - 1) / a) next := by
  simp only [line_choice]
  have : x * (a - b) ≠ 0 := by omega
  simp_all
example (x a b c : Nat) (next : Nat → Flow) (h : ¬ b ≤ a) :
    choice .greatest (fun n => (n * c ≤ x * (a - b) ∧ b ≤ a) ∧ 1 ≤ x) next = .fail .empty := by
  simp only [line_choice]
  simp [h]
end Spec
end Hence.Core
