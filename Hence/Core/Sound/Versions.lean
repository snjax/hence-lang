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

/-- A version that can be replaced, whatever comes next. -/
structure Replaceable where
  /-- The version with the code that the checker has read. -/
  old : Package
  /-- Its real code. -/
  code : Bytes
  gate : Spec.Upgradeable
  number : Nat
  /-- The price of a call that upgrades, up to the hand-over. -/
  cost : Nat

namespace Replaceable
variable (B : Replaceable)

def sig : String := B.gate.signature

/-- Where the contract stands, if nothing is known about the next version. -/
inductive Stage where
  | first (s : Spec.State)
  /-- The code `c` at the address `x` has taken over. -/
  | left (x : Address) (c : Bytes)

/-- What the world looks like in a stage. -/
def At [Hash] (asked : List Bytes) (me : Address) (j : State) : Stage → Prop
  | .first s => j.ledger.code me = B.code ∧ B.old.Ticks (blockTime j) ∧
      B.old.At asked (account me (install me B.old.runtime j)) (.idle s)
  | .left _ _ => j.ledger.code me = B.code

/-- How the stage changes in one entry. Only the authority can end the first one. -/
inductive Later (me : Address) (now : Nat) : Stage → Stage → Prop
  | first {s t : Spec.State} (moves : B.old.Moves me now none s t) : Later me now (.first s) (.first t)
  | leave {s u : Spec.State} {x : Address} {code : Bytes} {c : Spec.Ctx} (before : B.old.Moves me now none s u)
      (real : Genuine me now c) (allowed : B.gate.Allows u c) (some_ : code ≠ []) : Later me now (.first s) (.left x code)
  | left (x : Address) (c : Bytes) : Later me now (.left x c) (.left x c)

/-- Everything that a call into the contract can do. -/
inductive Does [Hash] (asked : List Bytes) (j : State) (f : Frame) (a : Outcome) : Stage → Stage → Prop
  /-- The version does what it says. It never reports an upgrade that did not happen. -/
  | first {s t : Spec.State} (meets : B.old.Meets asked j f s a t) (honest : Selects f.data B.sig → a.exit.success = false) :
      Does asked j f a (.first s) (.first t)
  /-- The authority has called for an upgrade, and the next code has not taken over. Nothing has changed. -/
  | undone {s : Spec.State} (x : Address) (named : Abi.input B.old.spec f.data = .method B.sig [x.val])
      (allowed : B.gate.Allows s (ctx j f)) (fail : a.exit.success = false) (back : a.pending = j) :
      Does asked j f a (.first s) (.first s)
  | leave {s : Spec.State} (x : Address) (named : Abi.input B.old.spec f.data = .method B.sig [x.val])
      (allowed : B.gate.Allows s (ctx j f)) (some_ : j.ledger.code x ≠ []) : Does asked j f a (.first s) (.left x (j.ledger.code x))
  | left (x : Address) (c : Bytes) : Does asked j f a (.left x c) (.left x c)

/-- What the checker has proved, all of it computed. -/
structure Checked : Prop where
  fronts : Fronts B.old B.code B.number
  runtime : B.old.Runtime
  arrives : ∃ steps, arrives B.old B.sig 59 B.cost steps = true
  entry : B.old.spec.methods.find? (·.canonical == B.sig) = some (B.gate.entry B.number)
  who : B.gate.who.within (B.old.spec.tables.map (·.name)) = true

end Replaceable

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
  /-- The second version at the address `x` runs. The first one left its storage in the state `was`. -/
  | second (x : Address) (was s : Spec.State)
  /-- The authority has named the address `x` when its code was `c` and not the second version. -/
  | astray (x : Address) (c : Bytes)

variable (C : Succession)

/-- The first version without its successor. -/
def base : Replaceable := ⟨C.old,C.code,C.upgrade.gate,C.upgrade.number,C.cost⟩

def sig : String := C.upgrade.gate.signature

/-- The state of the first version when it hands over to the code at `x`. -/
def leaving (s : Spec.State) (x : Address) : Spec.State :=
  s.update [⟨Spec.seat,[],.set (Spec.seated C.upgrade.number x.val)⟩]

/-- The state in which the second version begins. -/
def heritage (s : Spec.State) (x : Address) : Spec.State := C.upgrade.state (C.leaving s x)

def Ticks (now : Nat) : Prop := C.old.Ticks now ∧ C.new.Ticks now ∧ C.mover.Ticks now

/-- What the world looks like in a stage. The second version finds the storage of the first one, which is `before`. A slot
    where it has no entry holds what was left there, so the tables that it drops keep their last values. -/
def At [Hash] (asked : List Bytes) (me : Address) (j : State) : Stage → Prop
  | .first s => j.ledger.code me = C.code ∧ C.Ticks (blockTime j) ∧
      C.old.At asked (account me (install me C.old.runtime j)) (.idle s)
  | .second x was s => j.ledger.code me = C.code ∧ C.Ticks (blockTime j) ∧ j.ledger.code x = C.new.runtime ∧ precompile x = false ∧
      s Spec.seat [] = Spec.seated (C.upgrade.number+1) x.val ∧
      ∃ before : Sound.Account, C.old.At asked before (.idle was) ∧
        C.new.At asked (account me (install me C.new.runtime j)) (.idle s) before.storage
  | .astray _ _ => j.ledger.code me = C.code

/-- How the stage changes in one entry. An upgrade happens once, and only the authority can do it. -/
inductive Later (me : Address) (now : Nat) : Stage → Stage → Prop
  | first {s t : Spec.State} (moves : C.old.Moves me now none s t) : Later me now (.first s) (.first t)
  | upgrade {s u t : Spec.State} {x : Address} {c : Spec.Ctx} (before : C.old.Moves me now none s u) (real : Genuine me now c)
      (allowed : C.upgrade.gate.Allows u c) (after : C.new.Moves me now none (C.heritage u x) t) :
      Later me now (.first s) (.second x (C.leaving u x) t)
  | second {x : Address} {was s t : Spec.State} (moves : C.new.Moves me now none s t) :
      Later me now (.second x was s) (.second x was t)
  | leave {s u : Spec.State} {x : Address} {code : Bytes} {c : Spec.Ctx} (before : C.old.Moves me now none s u)
      (real : Genuine me now c) (allowed : C.upgrade.gate.Allows u c) (some_ : code ≠ []) (other : code ≠ C.new.runtime) :
      Later me now (.first s) (.astray x code)
  | astray (x : Address) (c : Bytes) : Later me now (.astray x c) (.astray x c)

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
      Does asked j f a (.first s) (.second x (C.leaving s x) (C.heritage s x))
  /-- The authority has called for an upgrade, and nothing has changed. There are no other reasons. -/
  | undone {s : Spec.State} (x : Address) (named : Abi.input C.old.spec f.data = .method C.sig [x.val])
      (allowed : C.upgrade.gate.Allows s (ctx j f)) (fail : a.exit.success = false) (back : a.pending = j)
      (why : f.gas < C.need ∨ 1024 ≤ j.depth ∨ f.readOnly = true ∨ j.ledger.code x ≠ C.new.runtime) :
      Does asked j f a (.first s) (.first s)
  | leave {s : Spec.State} (x : Address) (named : Abi.input C.old.spec f.data = .method C.sig [x.val])
      (allowed : C.upgrade.gate.Allows s (ctx j f)) (some_ : j.ledger.code x ≠ []) (other : j.ledger.code x ≠ C.new.runtime) :
      Does asked j f a (.first s) (.astray x (j.ledger.code x))
  | second {x : Address} {was s t : Spec.State} (passes : C.new.Passes .own asked j f s a t) :
      Does asked j f a (.second x was s) (.second x was t)
  | astray (x : Address) (c : Bytes) : Does asked j f a (.astray x c) (.astray x c)

/-- The second version has a field where the change writes this one, or the change does not write it. All fields that
    it writes are single words. -/
def settled (t : String) (p : Place) : Bool := !((C.upgrade.writes C.keep).map (·.1)).contains t ||
  match C.mover.layout.entries[p.entry]? with
  | some (.scalar slots) => C.new.layout.entries.any fun
    | .scalar mine => mine.contains (slots[p.field]?.getD 0)
    | _ => false
  | _ => false

/-- Whatever the change writes is a field of the second version. -/
def tidy : Bool := C.mover.places.all fun (t,p) => C.settled t p

/-- The second version has a field for this line. It has room for every key of the table that it takes over. -/
def typedLine (l : String × Spec.Carried) : Bool := C.new.spec.tables.any fun u => u.name == l.1 && match l.2 with
  | .value _ => u.keys.isEmpty
  | .table t => C.old.spec.tables.all fun v => v.name != t || Spec.roomier v.keys u.keys

def typed : Bool := C.upgrade.fields.all C.typedLine

/-- What the checker has proved. All but `sound` is computed. -/
structure Checked : Prop where
  base : C.base.Checked
  was : C.upgrade.old = C.old.spec
  next : C.new.Runtime
  alone : C.new.solitary = true
  other : C.new.runtime ≠ C.code
  still : C.new.spec.spares Spec.seat = true
  free : C.new.guard = none
  orderly : C.upgrade.orderly C.keep = true
  move : C.mover.spec = C.upgrade.move C.keep
  same : C.mover.runtime = C.new.runtime
  /-- No constructor of the second version runs, so nobody would write fields into its code. -/
  filled : C.mover.holes = [] ∧ C.new.holes = []
  single : C.mover.Single (C.upgrade.mover C.keep)
  name : (C.upgrade.mover C.keep).canonical = C.sig
  unlocked : C.mover.guard = none
  before : placed C.mover C.old (C.old.spec.tables.map fun t => (t.name,t.name)) [] (C.upgrade.fresh C.keep) = true
  after : placed C.new C.mover (C.upgrade.carry C.keep)
    (C.upgrade.fields.filterMap fun l => match l.2 with | .value _ => some l.1 | .table _ => none) [] = true
  tidy : C.tidy = true
  typed : C.typed = true
  seated : C.upgrade.fields.lookup Spec.seat = some (.value
    (.op .add (.lit ((C.upgrade.number+1) * 2^160)) (.op .mod Spec.held (.lit (2^160)))))
  seatBefore : C.mover.seats = true
  seatAfter : C.new.seats = true
  sound : C.upgrade.Sound C.new.spec

end Succession
end Hence.Core
