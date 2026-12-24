import Hence.Core.Tactic.Ordered

/-!
Products as sums of monomials. A nonlinear term over `Nat` equals a sum `c₁*m₁ + … ` where every
`mᵢ` is a product of atoms in one fixed order, so linear arithmetic can compare such terms.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Mono

/-- Syntax of polynomials over atoms. -/
inductive E where
  | num (n : Nat)
  | atom (i : Nat)
  | add (a b : E)
  | mul (a b : E)
  | pow (a : E) (n : Nat)
  deriving Repr

/-- A sum of coefficients times sorted lists of atoms. -/
abbrev P := List (Nat × List Nat)

variable (ρ : List Nat)

def look (i : Nat) : Nat := ρ.getD i 0

def E.den : E → Nat
  | .num n => n
  | .atom i => look ρ i
  | .add a b => a.den + b.den
  | .mul a b => a.den * b.den
  | .pow a n => a.den ^ n

/-- The product of a list, without a trailing one. -/
def prod : List Nat → Nat
  | [] => 1
  | [i] => look ρ i
  | i :: j :: r => look ρ i * prod (j :: r)

def term : Nat × List Nat → Nat
  | (c,[]) => c
  | (c,l) => if c = 1 then prod ρ l else c * prod ρ l

def sum : P → Nat
  | [] => 0
  | [t] => term ρ t
  | t :: u :: r => term ρ t + sum (u :: r)

theorem prod_cons (i : Nat) (l : List Nat) : prod ρ (i :: l) = look ρ i * prod ρ l := by
  cases l <;> simp [prod]
theorem term_eq (c : Nat) (l : List Nat) : term ρ (c,l) = c * prod ρ l := by
  cases l with
  | nil => simp [term,prod]
  | cons i l => unfold term; split <;> simp_all
theorem sum_cons (t : Nat × List Nat) (p : P) : sum ρ (t :: p) = t.1 * prod ρ t.2 + sum ρ p := by
  obtain ⟨c,l⟩ := t
  cases p <;> simp [sum,term_eq]

/-- Insertion of an atom into a sorted list. -/
def put (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => if Nat.ble i j then i :: j :: m else j :: put i m

/-- Merge of two sorted lists. -/
def merge : List Nat → List Nat → List Nat
  | [], m => m
  | i :: l, m => put i (merge l m)

theorem put_prod (i : Nat) : ∀ m, prod ρ (put i m) = look ρ i * prod ρ m
  | [] => by simp [put,prod]
  | j :: m => by
    unfold put
    split
    · rw [prod_cons]
    · rw [prod_cons,put_prod i m,prod_cons (l := m),Nat.mul_left_comm]
theorem merge_prod : ∀ l m, prod ρ (merge l m) = prod ρ l * prod ρ m
  | [], m => by simp [merge,prod]
  | i :: l, m => by rw [merge,put_prod,merge_prod l m,prod_cons (l := l),Nat.mul_assoc]

def less : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: l, j :: m => if Nat.beq i j then less l m else Nat.ble i j

/-- Insertion of one monomial into a sorted sum. -/
def insert (c : Nat) (l : List Nat) : P → P
  | [] => [(c,l)]
  | (d,m) :: p => if l = m then (c+d,m) :: p else if less l m then (c,l) :: (d,m) :: p
    else (d,m) :: insert c l p

theorem insert_sum (c : Nat) (l : List Nat) : ∀ p, sum ρ (insert c l p) = c * prod ρ l + sum ρ p
  | [] => by simp [insert,sum,term_eq]
  | (d,m) :: p => by
    unfold insert
    split
    · next h => subst h; simp only [sum_cons,Nat.add_mul]; omega
    · split
      · simp only [sum_cons]
      · simp only [sum_cons,insert_sum c l p]; omega

def addP : P → P → P
  | [], q => q
  | (c,l) :: p, q => insert c l (addP p q)
theorem addP_sum : ∀ p q, sum ρ (addP p q) = sum ρ p + sum ρ q
  | [], q => by simp [addP,sum]
  | (c,l) :: p, q => by simp only [addP,insert_sum,sum_cons,addP_sum p q]; omega

def mulT (c : Nat) (l : List Nat) : P → P
  | [] => []
  | (d,m) :: p => insert (c*d) (merge l m) (mulT c l p)
theorem mulT_sum (c : Nat) (l : List Nat) : ∀ p, sum ρ (mulT c l p) = c * prod ρ l * sum ρ p
  | [] => by simp [mulT,sum]
  | (d,m) :: p => by
    simp only [mulT,insert_sum,sum_cons,mulT_sum c l p,merge_prod,Nat.mul_add]
    congr 1
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm d]

def mulP : P → P → P
  | [], _ => []
  | (c,l) :: p, q => addP (mulT c l q) (mulP p q)
theorem mulP_sum : ∀ p q, sum ρ (mulP p q) = sum ρ p * sum ρ q
  | [], q => by simp [mulP,sum]
  | (c,l) :: p, q => by simp only [mulP,addP_sum,mulT_sum,sum_cons,mulP_sum p q,Nat.add_mul]

def powP (p : P) : Nat → P
  | 0 => [(1,[])]
  | n+1 => mulP (powP p n) p
theorem powP_sum (p : P) : ∀ n, sum ρ (powP p n) = sum ρ p ^ n
  | 0 => by simp [powP,sum,term]
  | n+1 => by rw [powP,mulP_sum,powP_sum p n,Nat.pow_succ]

def E.norm : E → P
  | .num 0 => []
  | .num n => [(n,[])]
  | .atom i => [(1,[i])]
  | .add a b => addP a.norm b.norm
  | .mul a b => mulP a.norm b.norm
  | .pow a n => powP a.norm n

theorem E.norm_sum : ∀ e : E, sum ρ e.norm = e.den ρ
  | .num 0 => rfl
  | .num (n+1) => rfl
  | .atom i => by simp [norm,sum,term,prod,den]
  | .add a b => by rw [norm,addP_sum,norm_sum a,norm_sum b,den]
  | .mul a b => by rw [norm,mulP_sum,norm_sum a,norm_sum b,den]
  | .pow a n => by rw [norm,powP_sum,norm_sum a,den]

theorem same (e f : E) (h : e.norm = f.norm) : e.den ρ = f.den ρ := by
  rw [← E.norm_sum,h,E.norm_sum]
theorem expand (e : E) (p : P) (h : e.norm = p) : e.den ρ = sum ρ p := by rw [← h,E.norm_sum]

end Mono
end Hence.Core.Tactic
