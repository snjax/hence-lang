import Lean
import generated.ABI

/- Simultaneous constraints on logical fields. No storage layout, order of writes,
   or choice of an algorithm for solving unknowns appears in this semantics. -/
namespace Protocol

structure Ref where
  owner : Nat
  deriving DecidableEq, Repr

structure Context (K : Type) where
  read : K → Nat
  sender : Nat
  static : Bool

-- A constructor can observe the deploying caller, but has no input ledger.
def zeroState {K : Type} : K → Nat := fun _ => 0

def initialContext {K : Type} (sender : Nat) : Context K :=
  ⟨zeroState, sender, false⟩

inductive Change (K : Type)
  | assign (key : K) (amount : Nat)
  | unknown (key : K)
  | credit (key : K) (amount : Nat)
  | debit (key : K) (amount : Nat)

def Change.target {K : Type} : Change K → K
  | .assign i _ | .unknown i | .credit i _ | .debit i _ => i

-- An assignment chooses the base of one equation. A free Nat base is
-- existential. Delta terms add on either side, including when keys alias.
structure Equation where
  bases : List (Option Nat) := []
  plus : Nat := 0
  minus : Nat := 0

def equation {K : Type} [DecidableEq K] (k : K) : List (Change K) → Equation
  | [] => {}
  | x::xs =>
    let r := equation k xs
    match x with
    | .assign i v => if k = i then {r with bases := some v :: r.bases} else r
    | .unknown i => if k = i then {r with bases := none :: r.bases} else r
    | .credit i v => if k = i then {r with plus := r.plus + v} else r
    | .debit i v => if k = i then {r with minus := r.minus + v} else r

def Equation.holds (r : Equation) (start finish : Nat) : Prop :=
  let fits := fun base => r.minus ≤ base ∧ finish + r.minus = base + r.plus
  match r.bases with
  | [] => fits start
  | [some v] => fits v
  | [none] => ∃ v : Nat, fits v
  | _ => False

def Equations {K : Type} [DecidableEq K] (cs : List (Change K)) (a b : K → Nat) :=
  ∀ k, (equation k cs).holds (a k) (b k)

structure Notice where
  entry : ABI.Entry
  args : List Nat

inductive Failure
  | error (reason : Notice)
  | forbidden
  | invalid

inductive Result
  | unit
  | integer (v : Nat)
  | text (v : String)
  | boolean (v : Bool)

structure Rules (K : Type) where
  changes : List (Change K) := []
  fault : Option Failure := none
  logs : List Notice := []

structure Answer (K : Type) extends Rules K where
  value : Result

variable {K : Type}

def Rules.combine (a b : Rules K) : Rules K :=
  ⟨a.changes ++ b.changes, a.fault.or b.fault, a.logs ++ b.logs⟩

def guard (p : Prop) [Decidable p] (reason : Notice) : Rules K :=
  { fault := if p then none else some (.error reason) }

def change (ctx : Context K) (effect : Change K) : Rules K :=
  let active := match effect with
    | .debit _ n | .credit _ n => n != 0
    | .assign .. => true
    | .unknown .. => false
  { changes := [effect], fault := if ctx.static && active then some .forbidden else none }

def emit (ctx : Context K) (event : Notice) : Rules K :=
  { logs := [event], fault := if ctx.static then some .forbidden else none }

def Answer.admits [DecidableEq K] (ans : Answer K) (invariant : (K → Nat) → Prop)
    (a b : K → Nat) : Prop :=
  ans.fault = none ∧ invariant b ∧ Equations ans.changes a b

def Answer.initializes [DecidableEq K] (ans : Answer K) (inv : (K → Nat) → Prop)
    (b : K → Nat) : Prop :=
  ans.admits inv zeroState b

section
variable [DecidableEq K] {cs : List (Change K)} {k : K} {a b : K → Nat}
  {ans : Answer K} {inv : (K → Nat) → Prop}

theorem equation_untouched (h : ∀ x ∈ cs, x.target ≠ k) : equation k cs = {} := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    have ne := Ne.symm (h x (by simp))
    have tail := ih (fun y hy => h y (by simp [hy]))
    cases x <;> simp only [Change.target] at ne <;> simp [equation, ne, tail]

theorem Equations.unchanged (eq : Equations cs a b) (h : ∀ x ∈ cs, x.target ≠ k) :
    b k = a k := by
  simpa [equation_untouched h, Equation.holds] using eq k

-- Even a written key can differ between solutions only with an explicit "= ?".
theorem Equations.agree {c : K → Nat} (left : Equations cs a b)
    (right : Equations cs a c) (h : Change.unknown k ∉ cs) : b k = c k := by
  have known : none ∉ (equation k cs).bases := by
    clear left right
    induction cs with
    | nil => simp [equation]
    | cons x xs ih =>
      have tail := ih (fun hx => h (List.mem_cons_of_mem _ hx))
      cases x <;> simp [equation] <;> split <;> simp_all
  have l := left k
  have r := right k
  unfold Equation.holds at l r
  cases e : (equation k cs).bases with
  | nil => simp only [e] at l r; omega
  | cons v vs =>
    cases vs with
    | cons => simp [e] at l
    | nil =>
      cases v with
      | none => simp [e] at known
      | some => simp only [e] at l r; omega

theorem Answer.initializes.default_zero (init : ans.initializes inv b)
    (h : ∀ x ∈ ans.changes, x.target ≠ k) : b k = 0 :=
  init.2.2.unchanged h

theorem empty_initialization :
    (⟨{}, .unit⟩ : Answer K).initializes inv b ↔ inv zeroState ∧ b = zeroState := by
  constructor
  · intro h
    have eq : b = zeroState := funext fun _ => h.default_zero (by simp)
    exact ⟨eq ▸ h.2.1, eq⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨rfl, ok, fun k => by simp [equation, Equation.holds]⟩

#print axioms Equations.agree
#print axioms Answer.initializes.default_zero
#print axioms empty_initialization
end

-- ABI types are checked on the binding, independently of the field equations.
class Argument (α : Type) where
  label : String
  encode : α → Nat

instance : Argument Nat := ⟨"uint256",id⟩
instance : Argument Ref := ⟨"address",Ref.owner⟩

def labelOf {α : Type} [Argument α] (_ : α) := Argument.label (α := α)
def signature (n : String) (xs : List String) := n ++ "(" ++ String.intercalate "," xs ++ ")"

def notice (entry : ABI.Entry) (kind name : String) (types : List String)
    (values : List Nat) (_ : entry.kind = kind ∧ entry.signature = signature name types) : Notice :=
  ⟨entry,values⟩

class Output (α : Type) where
  pack : α → Result
  accepts : List String → Bool
instance : Output Nat := ⟨.integer, fun t => t == ["uint256"] || t == ["uint8"]⟩
instance : Output String := ⟨.text, fun t => t == ["string"]⟩
instance : Output Bool := ⟨.boolean, fun t => t == ["bool"]⟩

def answer {α : Type} [Output α] (entry : ABI.Entry) (rules : Rules K) (v : α)
    (_ : Output.accepts (α := α) entry.outputs = true) : Answer K := ⟨rules,Output.pack v⟩

structure Endpoint (K : Type) where
  entry : ABI.Entry
  invoke : Context K → (Nat → Nat) → Answer K

def endpoint (entry : ABI.Entry) (kind name : String) (types : List String)
    (invoke : Context K → (Nat → Nat) → Answer K)
    (_ : entry.kind = kind ∧ entry.signature = signature name types) : Endpoint K :=
  ⟨entry,invoke⟩

def complete (api : List (ABI.Entry × List ABI.Word)) (methods : List (Endpoint K)) : Bool :=
  let expected := api.map (·.1.signature)
  let actual := methods.map (·.entry.signature)
  expected.length == actual.length && expected.all actual.contains && actual.all expected.contains &&
    actual.eraseDups.length == actual.length

end Protocol

