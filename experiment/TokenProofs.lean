import Notation
import FixedToken

-- Auxiliary normal forms used by the arithmetic and storage proofs.
-- Fixed.Certificate.equivalent proves both directions from FixedToken.lean.
namespace ERC20
abbrev Account := FixedToken.Account
abbrev Balances := Account → Nat
abbrev Allowances := Account → Account → Nat
def supply := FixedToken.supply
def unlimited := FixedToken.unlimited
def zero : Account := ⟨0⟩

def issued (accounts : List Account) (b : Balances) := (accounts.map b).sum = supply

def transfer (b c : Balances) (s d : Account) (n : Nat) :=
  s ≠ zero ∧ d ≠ zero ∧ Delta.valid b c [(s,n)] [(d,n)]

def approve (a c : Allowances) (o t : Account) (n : Nat) :=
  o ≠ zero ∧ t ≠ zero ∧ ∀ i j, c i j = if i = o ∧ j = t then n else a i j

def transferFrom (b c : Balances) (a r : Allowances) (s d t : Account) (n : Nat) :=
  transfer b c s d n ∧
  if a s t = unlimited then r = a
  else n ≤ a s t ∧ approve a r s t (a s t - n)

inductive Failure where
  | empty
  | insufficient (account : Account) (balance required : Nat)
  deriving DecidableEq, Repr

def why (typed : Bool) (s : Account) (b n : Nat) :=
  if typed then Failure.insufficient s b n else .empty

def set (b : Balances) (a : Account) (v : Nat) : Balances :=
  fun i => if i = a then v else b i

-- The typed diagnostic is optional. A debit itself is a partial operation.
def run (typed : Bool) (b : Balances) (src dst : Account) (n : Nat) :
    Except Failure Balances := do
  if src = zero ∨ dst = zero then throw .empty
  let some left := debit (b src) n | throw (why typed src (b src) n)
  let r := set b src left
  return set r dst (r dst + n)

-- Extract the optional diagnostic on one insufficient input, then prove
-- the choice and all three encoded arguments for arbitrary balances.
def transferError : Option ABI.Entry :=
  match (FixedToken.move ⟨fun _ => 0, 1, false⟩ ⟨1⟩ ⟨2⟩ 1).fault with
  | some (.error r) => some r.entry
  | _ => none

theorem diagnostic (read : FixedToken.Key → Nat) (s d : Account) (n : Nat) (hd : d ≠ zero) :
    (FixedToken.move ⟨read,s.owner,false⟩ s d n).fault =
      if n ≤ read (.balance s) then none else
        transferError.map (fun e => Protocol.Failure.error ⟨e,[s.owner, read (.balance s), n]⟩) := by
  change d ≠ FixedToken.zero at hd
  by_cases h : n ≤ read (.balance s) <;>
    simp [FixedToken.move, Protocol.guard, Protocol.Rules.combine, Protocol.change,
      Protocol.emit, hd, h] <;> rfl

theorem debit_domain (b n r : Nat) : debit b n = some r ↔ r + n = b := by
  unfold debit
  split <;> simp <;> omega

theorem insufficient (t : Bool) (b : Balances) (s d : Account) (n : Nat)
    (hs : s ≠ zero) (hd : d ≠ zero) (h : b s < n) :
    run t b s d n = .error (why t s (b s) n) := by
  simp [run, debit, hs, hd, Nat.not_le.mpr h]
  rfl

theorem exact_transfer (t : Bool) (b c : Balances) (s d : Account) (n : Nat) :
    run t b s d n = .ok c ↔ transfer b c s d n := by
  by_cases hs : s = zero
  · simp [run, transfer, hs, throw, throwThe, bind, Except.bind]
  by_cases hd : d = zero
  · simp [run, transfer, hd, throw, throwThe, bind, Except.bind]
  by_cases h : n ≤ b s
  · simp [run, transfer, hs, hd, debit, h, pure, Except.pure]
    constructor
    · rintro rfl a
      unfold set
      grind
    · intro eq
      funext a
      specialize eq a
      unfold set
      grind
  · rw [insufficient t b s d n hs hd (by omega)]
    simp [transfer, h]

theorem alias (t : Bool) (b : Balances) (s : Account) (n : Nat) (hs : s ≠ zero) :
    run t b s s n = .ok b ↔ n ≤ b s := by
  rw [exact_transfer]
  simp [transfer, hs]

def credit (i k : Account) (v : Nat) := if i = k then v else 0
def occurrences (xs : List Account) (k : Account) := (xs.map (fun i => credit i k 1)).sum

theorem sum_transfer {b c : Balances} {s d : Account} {n : Nat}
    (h : transfer b c s d n) (xs : List Account) :
    (xs.map c).sum + occurrences xs s * n = (xs.map b).sum + occurrences xs d * n := by
  induction xs with
  | nil => simp [occurrences]
  | cons a xs ih =>
    have ha := ((Delta.pair ..).mp h.2.2).2 a
    simp only [occurrences, List.map_cons, List.sum_cons, Nat.add_mul, credit] at ih ⊢
    by_cases u : a = s <;> by_cases v : a = d <;> simp only [u, v, ite_true, ite_false, Nat.one_mul, Nat.zero_mul] at ha ⊢ <;> grind

theorem supply_preserved {b c : Balances} {s d : Account} {n : Nat}
    (h : transfer b c s d n) (xs : List Account)
    (hs : occurrences xs s = 1) (hd : occurrences xs d = 1) (pre : issued xs b) :
    issued xs c := by
  have eq := sum_transfer h xs
  rw [hs, hd] at eq
  unfold issued at *
  omega

def approved (a : Allowances) (o s : Account) (n : Nat) : Allowances :=
  fun i j => if i = o ∧ j = s then n else a i j

theorem approve_exact (a : Allowances) (o s : Account) (n : Nat)
    (ho : o ≠ zero) (hs : s ≠ zero) : approve a (approved a o s n) o s n :=
  ⟨ho, hs, fun _ _ => rfl⟩

def spend (a : Allowances) (o s : Account) (n : Nat) : Option Allowances :=
  if a o s = unlimited then some a else
    (debit (a o s) n).map (approved a o s)

theorem allowance_exact (a : Allowances) (o s : Account) (n : Nat)
    (ho : o ≠ zero) (hs : s ≠ zero) {b c : Balances} {d : Account}
    (tx : transfer b c o d n) (a' : Allowances) :
    spend a o s n = some a' ↔ transferFrom b c a a' o d s n := by
  simp only [transferFrom, tx, true_and, spend]
  by_cases inf : a o s = unlimited
  · simp [inf, eq_comm]
  by_cases h : n ≤ a o s
  · simp [inf, debit, h]
    constructor
    · rintro rfl
      exact approve_exact _ _ _ _ ho hs
    · intro p
      funext i j
      exact (p.2.2 i j).symm
  · simp [inf, debit, h]

#print axioms diagnostic
#print axioms debit_domain
#print axioms insufficient
#print axioms exact_transfer
#print axioms alias
#print axioms supply_preserved
#print axioms approve_exact
#print axioms allowance_exact
end ERC20
