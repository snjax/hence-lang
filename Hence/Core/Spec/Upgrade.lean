import Hence.Core.Spec.Reverts

/-!
Replacing the code of a contract. The first version says who may do it. The
second version says what every state of the first one becomes, as a function of
the old state alone. So an upgrade cannot fail and nothing is left to its caller.

Here is what the declarations mean. `Host` turns them into an ordinary
specification, which is what `Spec.parse` returns for such a source.
-/
namespace Hence.Core.Spec

/-- One address may replace the code, through one method with the address of the new code. -/
structure Upgradeable where
  who : Expr
  method : String := "upgradeTo"
  line : Nat := 0
  deriving Repr, DecidableEq

def Upgradeable.signature (x : Upgradeable) : String := s!"{x.method}(address)"

/-- What a new field starts with. -/
inductive Carried where
  /-- One number, computed from the old state. -/
  | value (e : Expr)
  /-- Every entry of an old table. -/
  | table (name : String)
  deriving Repr, DecidableEq

structure Upgrade where
  old : Spec
  /-- One line for every field of the new version. -/
  fields : List (String × Carried)
  /-- The views, by signature, whose answers may change. -/
  except : List String := []
  /-- Who may replace the old code, the place of the old version in the sequence, and its specification
      with these two, see `Version.host`. -/
  gate : Upgradeable
  number : Nat := 1
  was : Spec
  line : Nat := 0
  deriving Repr, DecidableEq

/-- A contract with its place in a sequence of upgrades. -/
structure Version where
  spec : Spec
  upgradeable : Option Upgradeable := none
  upgrade : Option Upgrade := none
  deriving Repr, DecidableEq

/-- The first version has the number one. -/
def Version.number (v : Version) : Nat := match v.upgrade with | some u => u.number + 1 | none => 1

/-! ### Meaning -/

/-- Only this caller may replace the code, without ether and outside of every other call of the contract. -/
def Upgradeable.Allows (x : Upgradeable) (s : State) (c : Ctx) : Prop :=
  x.who.eval s nobody [] = some c.sender ∧ c.value = 0

/-- What the old state becomes. The code is replaced in the same transaction, so nobody sees one without the other. -/
def Upgrade.state (u : Upgrade) (s : State) : State := fun t ks =>
  match u.fields.lookup t with
  | some (.value e) => if ks = [] then (e.eval s nobody []).getD 0 else 0
  | some (.table t') => s t' ks
  | none => 0

/-- Both flows ask the same and end the same way, apart from the state, the logs and the reason of a
    failure. A view opens no window, so the state that comes with an answer is not used. -/
def Flow.Alike : Flow → Flow → Prop
  | .done r, .done r' => r.values = r'.values
  | .fail _, .fail _ => True
  | .call q none k, .call q' none k' => q = q' ∧ ∀ s s' a, (k s a).Alike (k' s' a)
  | _, _ => False

/-- What has to be proved about an upgrade to `new`. -/
structure Upgrade.Sound (u : Upgrade) (new : Spec) : Prop where
  /-- Every line has a value, in every state that the old invariants allow. -/
  total : ∀ s, Valid u.old s → ∀ t e, (t,.value e) ∈ u.fields → (e.eval s nobody []).isSome = true
  /-- The new invariants hold from the start. -/
  valid : ∀ s, Valid u.old s → Valid new (u.state s)
  /-- A view that both versions have gives the same answer before and after. -/
  views : ∀ s, Valid u.old s → ∀ m ∈ u.old.methods, m.view = true → m.canonical ∉ u.except →
    ∀ m' ∈ new.methods, m'.view = true → m'.canonical = m.canonical → ∀ c args,
      (u.old.enter s c (.method m.canonical args)).Alike (new.enter (u.state s) c (.method m.canonical args))

/-- Old fields that no line reads. The report names them, because their values are lost. -/
def Upgrade.dropped (u : Upgrade) : List String :=
  (u.old.tables.map (·.name)).filter fun t => !u.fields.any fun
    | (_,.value e) => e.reads t
    | (_,.table t') => t' == t

end Hence.Core.Spec
