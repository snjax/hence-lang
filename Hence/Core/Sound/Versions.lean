import Hence.Core.Sound.Passing
import Hence.Core.Sound.Embed
import Hence.Core.Spec.Move
import Hence.Core.Exec.Untouched

/-! Two versions of one contract, and the change between them.

The account always has the code of the first version. In the stage `first` it
answers by itself. After the upgrade the second version answers from its own
address. Its specification holds from then on, in the state that the upgrade
declares. The third stage is only for an address that the authority has named
although its code is not the second version. Then nothing is claimed any more. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Calls World.Execution Storage Sound

/-- What the certificate of the second version speaks about. -/
structure Succession where
  /-- The first version, with the code that the checker has read. -/
  old : Package
  /-- Its real code. -/
  code : Bytes
  new : Package
  /-- The change of the storage, a method of the new code. -/
  mover : Package
  upgrade : Spec.Upgrade
  /-- The numbers that keep their place. -/
  keep : List String
  /-- The price of a call that upgrades, up to the hand-over. -/
  cost : Nat

namespace Succession

/-- Where the contract stands. -/
inductive Stage where
  | first (s : Spec.State)
  /-- The second version at the address `x` runs. -/
  | second (x : Address) (s : Spec.State)
  /-- The authority has named the address `x`, and the code there is not the second version. -/
  | astray (x : Address)

variable (C : Succession)

def sig : String := C.upgrade.gate.signature

/-- The state of the first version when it hands over to the code at `x`. -/
def leaving (s : Spec.State) (x : Address) : Spec.State :=
  s.update [⟨Spec.seat,[],.set (Spec.seated C.upgrade.number x.val)⟩]

/-- The state in which the second version begins. -/
def heritage (s : Spec.State) (x : Address) : Spec.State := C.upgrade.state (C.leaving s x)

def Ticks (now : Nat) : Prop := C.old.Ticks now ∧ C.new.Ticks now ∧ C.mover.Ticks now

/-- What the world looks like in a stage. -/
def At [Hash] (asked : List Bytes) (me : Address) (j : State) : Stage → Prop
  | .first s => j.ledger.code me = C.code ∧ C.Ticks (blockTime j) ∧
      C.old.At asked (account me (install me C.old.runtime j)) (.idle s)
  | .second x s => j.ledger.code me = C.code ∧ C.Ticks (blockTime j) ∧ j.ledger.code x = C.new.runtime ∧ precompile x = false ∧
      s Spec.seat [] = Spec.seated (C.upgrade.number+1) x.val ∧
      C.new.At asked (account me (install me C.new.runtime j)) (.idle s)
  | .astray x => j.ledger.code me = C.code ∧ j.ledger.code x ≠ [] ∧ j.ledger.code x ≠ C.new.runtime

/-- How the stage changes within one transaction. An upgrade happens once, and only the authority can do it. -/
inductive Later (me : Address) (now : Nat) : Stage → Stage → Prop
  | first {s t : Spec.State} (moves : C.old.Moves me now none s t) : Later me now (.first s) (.first t)
  | upgrade {s u t : Spec.State} {x : Address} {c : Spec.Ctx} (before : C.old.Moves me now none s u) (real : Genuine me now c)
      (allowed : C.upgrade.gate.Allows u c) (after : C.new.Moves me now none (C.heritage u x) t) :
      Later me now (.first s) (.second x t)
  | second {x : Address} {s t : Spec.State} (moves : C.new.Moves me now none s t) : Later me now (.second x s) (.second x t)
  | leave {s u : Spec.State} {x : Address} {c : Spec.Ctx} (before : C.old.Moves me now none s u) (real : Genuine me now c)
      (allowed : C.upgrade.gate.Allows u c) : Later me now (.first s) (.astray x)
  | astray (x : Address) : Later me now (.astray x) (.astray x)

/-- With this gas an upgrade to the second version cannot fail for lack of gas. -/
def need : Nat :=
  let m := (C.mover.gas.lookup C.sig).getD 0
  C.cost + 2639 + max (m + m/63 + 1) (64*(moving 0 + 2160))

/-- Everything that a call into the contract can do. -/
inductive Does [Hash] (asked : List Bytes) (j : State) (f : Frame) (a : Outcome) : Stage → Stage → Prop
  /-- The first version does what it says. It never reports an upgrade that did not happen. -/
  | first {s t : Spec.State} (meets : C.old.Meets asked j f s a t) (honest : Selects f.data C.sig → a.exit.success = false) :
      Does asked j f a (.first s) (.first t)
  | upgrade {s : Spec.State} (x : Address) (named : Abi.input C.old.spec f.data = .method C.sig [x.val])
      (allowed : C.upgrade.gate.Allows s (ctx j f)) (exit : a.exit = .returned []) (kept : Kept f.owner j a.pending)
      (logs : a.pending.ledger.state.logs = j.ledger.state.logs) :
      Does asked j f a (.first s) (.second x (C.heritage s x))
  /-- The authority has called for an upgrade, and nothing has changed. There are no other reasons. -/
  | undone {s : Spec.State} (x : Address) (named : Abi.input C.old.spec f.data = .method C.sig [x.val])
      (allowed : C.upgrade.gate.Allows s (ctx j f)) (fail : a.exit.success = false) (back : a.pending = j)
      (why : f.gas < C.need ∨ 1024 ≤ j.depth ∨ f.readOnly = true ∨ j.ledger.code x ≠ C.new.runtime) :
      Does asked j f a (.first s) (.first s)
  | leave {s : Spec.State} (x : Address) (named : Abi.input C.old.spec f.data = .method C.sig [x.val])
      (allowed : C.upgrade.gate.Allows s (ctx j f)) (other : j.ledger.code x ≠ C.new.runtime) :
      Does asked j f a (.first s) (.astray x)
  | second {x : Address} {s t : Spec.State} (passes : C.new.Passes asked j f s a t) :
      Does asked j f a (.second x s) (.second x t)
  | astray (x : Address) : Does asked j f a (.astray x) (.astray x)

/-- What the checker has proved. All but `sound` is computed. -/
structure Checked : Prop where
  fronts : Fronts C.old C.code C.upgrade.number
  runtime : C.old.Runtime
  arrives : ∃ steps, arrives C.old C.sig 59 C.cost steps = true
  entry : C.old.spec.methods.find? (·.canonical == C.sig) = some (C.upgrade.gate.entry C.upgrade.number)
  was : C.upgrade.old = C.old.spec
  who : C.upgrade.gate.who.within (C.old.spec.tables.map (·.name)) = true
  next : C.new.Runtime
  alone : C.new.alone = true
  other : C.new.runtime ≠ C.code
  still : C.new.spec.spares Spec.seat = true
  free : C.new.guard = none
  orderly : C.upgrade.orderly C.keep = true
  move : C.mover.spec = C.upgrade.move C.keep
  same : C.mover.runtime = C.new.runtime
  single : C.mover.Single (C.upgrade.mover C.keep)
  name : (C.upgrade.mover C.keep).canonical = C.sig
  unlocked : C.mover.guard = none
  before : placed C.mover C.old (C.old.spec.tables.map fun t => (t.name,t.name)) [] (C.upgrade.fresh C.keep) = true
  after : placed C.new C.mover (C.upgrade.carry C.keep)
    (C.upgrade.fields.filterMap fun l => match l.2 with | .value _ => some l.1 | .table _ => none) [] = true
  seated : C.upgrade.fields.lookup Spec.seat = some (.value
    (.op .add (.lit ((C.upgrade.number+1) * 2^160)) (.op .mod Spec.held (.lit (2^160)))))
  seatBefore : C.mover.seats = true
  seatAfter : C.new.seats = true
  sound : C.upgrade.Sound C.new.spec

end Succession
end Hence.Core
