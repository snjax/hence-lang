import FormalEVM.DSL.Source.CheckedUpdate

/-! Necessary conditions on arguments, inferred before reading storage.
    Only strict operands are visited. At an iterate boundary, the result
    becomes unknown while preserved input names and constants flow forward.
    No fact about a particular storage layout or solver is assumed. -/
namespace FormalEVM.IR.Checked.Update.Filter
open DSL.Checked

inductive Guard where
  | different (i j : Nat)
  | bits (i width : Nat)
  deriving DecidableEq, Repr

def Guard.accepts (args : List Nat) : Guard → Bool
  | .different i j => decide (args[i]?.getD 0 ≠ args[j]?.getD 0)
  | .bits i n => decide (args[i]?.getD 0 < 2^n)

def Accepts (args : List Nat) (gs : List Guard) := ∀ g ∈ gs, Guard.accepts args g = true

inductive Fact where
  | param (i : Nat)
  | minimum (n : Nat)
  deriving Repr

def Fact.holds (args : List Nat) (n : Nat) : Fact → Prop
  | .param i => n = args[i]?.getD 0
  | .minimum k => k ≤ n

def Fact.lo : Fact → Nat
  | .param _ => 0
  | .minimum k => k

inductive Known (args : List Nat) : List Nat → List Fact → Prop where
  | nil : Known args [] []
  | cons {x xs k ks} : Fact.holds args x k → Known args xs ks → Known args (x::xs) (k::ks)

def atom (env : List Fact) : Expr → Fact
  | .arg i => env[i]?.getD (.minimum 0)
  | .lit n => .minimum n
  | _ => .minimum 0

variable {args xs : List Nat} {env : List Fact} {a b i j : Expr} {x y z : Nat}
private theorem get (h : Known args xs env) (k : Nat) (ok : xs[k]? = some x) :
    Fact.holds args x (env[k]?.getD (.minimum 0)) := by
  induction h generalizing k with
  | nil => simp at ok
  | cons head _ ih =>
    cases k with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at ok; subst x; exact head
    | succ k => exact ih k ok

theorem atom_holds (h : Known args xs env) (ok : a.eval xs = some x) :
    Fact.holds args x (atom env a) := by
  cases a with
  | arg i => exact get h i ok
  | lit n => simp [Expr.eval] at ok; simp [atom,Fact.holds,ok]
  | _ => exact Nat.zero_le _

theorem atom_lower (h : Known args xs env) (ok : a.eval xs = some x) :
    (atom env a).lo ≤ x := by
  have got := atom_holds h ok
  cases e : atom env a with
  | minimum => rw [e] at got; exact got
  | param => exact Nat.zero_le _

private theorem operands {op : Bin} (ok : (Expr.bin op a b).eval xs = some z) :
    ∃ x y, a.eval xs = some x ∧ b.eval xs = some y ∧ op.eval x y = some z := by
  cases ha : a.eval xs <;> cases hb : b.eval xs <;> simp [Expr.eval,ha,hb] at ok ⊢
  exact ok

/-- In a strict two-way selection the scale cannot fall below the smaller
    alternative. A successful division by a boolean has denominator one. -/
def lower (env : List Fact) : Expr → Nat
  | .bin .div (.bin .add (.bin .mul a (.test .eq i (.lit 0)))
      (.bin .mul b (.test .lt (.lit 0) j))) (.test _ _ _) =>
    if i = j then min (atom env a).lo (atom env b).lo else 0
  | e => (atom env e).lo

private theorem select_lower {op : Test} {u v : Expr} (h : Known args xs env)
    (ok : (Expr.bin .div (.bin .add (.bin .mul a (.test .eq i (.lit 0)))
      (.bin .mul b (.test .lt (.lit 0) i))) (.test op u v)).eval xs = some z) :
    min (atom env a).lo (atom env b).lo ≤ z := by
  obtain ⟨s,d,weighted,cond,divide⟩ := operands ok
  obtain ⟨m,n,l,r,plus⟩ := operands weighted
  obtain ⟨x,x',ax,ix,mult⟩ := operands l
  obtain ⟨y,y',by',iy,mult'⟩ := operands r
  have small := Nat.le_trans (Nat.min_le_left _ (atom env b).lo) (atom_lower h ax)
  have large := Nat.le_trans (Nat.min_le_right (atom env a).lo _) (atom_lower h by')
  have one : d = 1 := by
    cases u' : u.eval xs <;> cases v' : v.eval xs <;> simp [Expr.eval,u',v'] at cond
    cases op <;> simp only [Test.eval] at cond <;> split at cond <;> subst d <;> simp [Bin.eval,div] at divide ⊢
  subst d
  simp only [Bin.eval,mul] at mult mult'
  simp only [Bin.eval,add] at plus
  split at mult <;> simp at mult
  split at mult' <;> simp at mult'
  split at plus <;> simp at plus
  simp [Bin.eval,div] at divide
  cases k : i.eval xs with
  | none => simp [Expr.eval,k] at ix
  | some k' =>
    cases k' <;> simp [Expr.eval,k,Test.eval] at ix iy <;> subst x' y' <;>
      simp at mult mult' <;> omega

theorem lower_le (h : Known args xs env) (ok : a.eval xs = some x) :
    lower env a ≤ x := by
  unfold lower
  split
  · split
    · subst_vars; exact select_lower h ok
    exact Nat.zero_le _
  exact atom_lower h ok

/-- A power-of-two necessary bound on one input of a checked product.
    Recheck the proposed exponent with exact multiplication. -/
def bound (u : Fact) (m : Nat) : List Guard :=
  match u with
  | .minimum _ => []
  | .param k =>
    let n := 256 - m.log2
    if 0 < n ∧ n < 256 ∧ 2^256 ≤ 2^n * m then [.bits k n] else []

private theorem bounded {f : Fact} {m : Nat} (ok : Fact.holds args x f)
    (low : m ≤ y) (word : x*y < 2^256) : Accepts args (bound f m) := by
  unfold bound
  split
  · simp [Accepts]
  next k =>
    simp only [Fact.holds] at ok
    dsimp only
    split
    next h =>
      simp only [Accepts,List.mem_singleton,forall_eq,Guard.accepts,decide_eq_true_eq,← ok]
      apply Decidable.byContradiction
      intro bad
      exact Nat.not_le_of_gt word (Nat.le_trans h.2.2 (Nat.mul_le_mul (Nat.le_of_not_gt bad) low))
    simp [Accepts]

def divisor (env : List Fact) : Expr → List Guard
  | .bin .sub (.lit 1) (.test .eq a b) =>
    match atom env a, atom env b with
    | .param i, .param j => [.different i j]
    | _, _ => []
  | _ => []

private theorem equality (ok : (Expr.test .eq a b).eval xs = some z) :
    ∃ x y, a.eval xs = some x ∧ b.eval xs = some y ∧ (if x = y then 1 else 0) = z := by
  cases ha : a.eval xs <;> cases hb : b.eval xs <;> simp [Expr.eval,ha,hb] at ok ⊢
  exact ok

private theorem distinct (h : Known args xs env) (ok : b.eval xs = some y)
    (pos : y ≠ 0) : Accepts args (divisor env b) := by
  unfold divisor
  split
  · obtain ⟨_,_,one,eq,sub⟩ := operands ok
    simp [Expr.eval] at one
    obtain ⟨u,v,left,right,test⟩ := equality eq
    split
    next i j ai bj =>
      have l := atom_holds h left
      have r := atom_holds h right
      rw [ai] at l
      rw [bj] at r
      simp only [Accepts,List.mem_singleton,forall_eq,Guard.accepts,decide_eq_true_eq]
      simp only [Fact.holds] at l r
      rw [← l,← r]
      intro same
      simp [same] at test
      simp [Bin.eval,DSL.Checked.sub,← one,← test] at sub
      omega
    simp [Accepts]
  simp [Accepts]

def atRoot (env : List Fact) (a b : Expr) : Bin → List Guard
  | .div => divisor env b
  | .mul => bound (atom env a) (lower env b) ++ bound (atom env b) (lower env a)
  | _ => []

theorem append {l r : List Guard} (a : Accepts args l) (b : Accepts args r) : Accepts args (l++r) :=
  fun g h => (List.mem_append.mp h).elim (a g) (b g)

theorem root {op : Bin} (h : Known args xs env) (ha : a.eval xs = some x)
    (hb : b.eval xs = some y) (ok : op.eval x y = some z) : Accepts args (atRoot env a b op) := by
  cases op with
  | div =>
    apply distinct h hb
    intro zero
    simp [Bin.eval,div,zero] at ok
  | mul =>
    simp only [Bin.eval,mul] at ok
    split at ok
    next w =>
      exact append (bounded (atom_holds h ha) (lower_le h hb) w)
        (bounded (atom_holds h hb) (lower_le h ha) (Nat.mul_comm x y ▸ w))
    contradiction
  | _ => simp [Accepts,atRoot]

def conditions (env : List Fact) : Expr → List Guard
  | .bin op a b => atRoot env a b op ++ conditions env a ++ conditions env b
  | .test _ a b => conditions env a ++ conditions env b
  | _ => []

theorem strict (h : Known args xs env) (ok : a.eval xs = some x) :
    Accepts args (conditions env a) := by
  induction a generalizing x with
  | bin op a b ia ib =>
    obtain ⟨_,_,ha,hb,hx⟩ := operands ok
    exact append (append (root h ha hb hx) (ia ha)) (ib hb)
  | test op a b ia ib =>
    cases ha : a.eval xs <;> cases hb : b.eval xs <;> simp [Expr.eval,ha,hb] at ok
    exact append (ia ha) (ib hb)
  | _ => simp [conditions,Accepts]

end FormalEVM.IR.Checked.Update.Filter
