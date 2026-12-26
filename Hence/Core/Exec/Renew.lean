import Hence.Core.Exec.Verify
import Hence.Core.Sound.Handed

/-! Certificates of contracts with upgrades.

A version that can be replaced starts with a fixed prologue, see
backend/core/upgrade.py. The paths of its code are explored with the two
hand-overs masked. What the real bytes do there is a theorem, and here the
conditions of this theorem are computed. -/
namespace Hence.Core
open EVM (Bytes)

/-- What a verified version that can be replaced proves. `B.code` are its real bytes, `init` creates it. -/
structure VerifiedReplaceable (source : String) (v : Spec.Version) (B : Replaceable) (init : Bytes) (need : Nat)
    (skip : List (List Nat)) : Prop where
  source : Spec.version source = .ok v
  host : v.host = B.old.spec
  gate : v.upgradeable = some B.gate
  number : v.number = B.number
  guarantee : B.Guarantee init need
  reasons : B.old.Reasons skip

/-- The most that a call pays before it hands the storage over. -/
def Package.handing (P : Package) (sig : String) (steps : Nat) : Nat :=
  ((Exec.ways P.spec).filter (Sound.isWay sig)).foldl (init := 0) fun n w =>
    match Exec.exec P.text steps (w.route P.spec).start with
    | .ok ls => ls.foldl (fun n l => if l.kind == .returned then max n l.state.cost else n) n
    | .error _ => n

/-- What is computed about a version that can be replaced, apart from its runs. -/
def Replaceable.passes (B : Replaceable) (steps : Nat) : Bool :=
  B.old.fronts B.code B.number && Sound.arrives B.old B.sig 59 B.cost steps &&
    decide (B.old.spec.methods.find? (·.canonical == B.sig) = some (B.gate.entry B.number)) &&
    B.gate.who.within (B.old.spec.tables.map (·.name))

theorem Replaceable.passes_sound {B : Replaceable} {steps : Nat} (h : B.passes steps = true) (runtime : B.old.Runtime) :
    B.Checked := by
  simp only [Replaceable.passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨Sound.fronts_sound h.1.1.1,runtime,⟨steps,h.1.1.2⟩,h.1.2,h.2⟩

/-! ### Two versions -/

/-- The fields that the change writes and the second version does not have there, for the reader. -/
def Succession.astray (C : Succession) : String :=
  let own := fun t => ((C.new.spec.tables.map (·.name)).find? (Spec.freshName · == t)).getD t
  let names := (C.mover.places.filter fun (t,p) => !C.settled t p).map (own ·.1)
  if names.isEmpty then "" else s!", but {", ".intercalate names} has none"

/-- The fields for which this is not true. -/
def Succession.cramped (C : Succession) : String :=
  let names := (C.upgrade.fields.filter (!C.typedLine ·)).map (·.1)
  if names.isEmpty then "" else s!", but not {", ".intercalate names}"

/-- What is computed about two versions and the change between them, each with a text for the reader. -/
def Succession.conditions (C : Succession) : List (String × Bool) := [
  ("the upgrade starts from the version whose package is given",decide (C.upgrade.old = C.old.spec)),
  ("the second version calls nobody and does not look at its own code",C.new.solitary && C.new.guard.isNone),
  ("the two versions have different code",C.new.runtime != C.code),
  ("no method of the second version writes the number of the version",C.new.spec.spares Spec.seat),
  ("every line of the upgrade writes a place of its own",C.upgrade.orderly C.keep),
  ("the change of the storage is the declared one",decide (C.mover.spec = C.upgrade.move C.keep)),
  ("the second version changes the storage itself",C.mover.runtime == C.new.runtime && C.mover.guard.isNone),
  ("the second version has no field in its code",C.mover.holes.isEmpty && C.new.holes.isEmpty),
  ("the method that changes the storage has the name of the one that upgrades",(C.upgrade.mover C.keep).canonical == C.sig),
  ("the change finds the storage of the first version",
    Sound.placed C.mover C.old (C.old.spec.tables.map fun t => (t.name,t.name)) [] (C.upgrade.fresh C.keep)),
  ("the second version finds every field where the change has left it",Sound.placed C.new C.mover (C.upgrade.carry C.keep)
    (C.upgrade.fields.filterMap fun l => match l.2 with | .value _ => some l.1 | .table _ => none) []),
  (s!"every field that the change writes has a place in the second version{C.astray}",C.tidy),
  (s!"every field of the second version has room for the keys of the table that it takes over{C.cramped}",C.typed),
  ("the upgrade writes the number of the next version",decide (C.upgrade.fields.lookup Spec.seat = some (.value
    (.op .add (.lit ((C.upgrade.number+1) * 2^160)) (.op .mod Spec.held (.lit (2^160))))))),
  ("the number of the version has a word of its own",C.mover.seats && C.new.seats)]

def Succession.passes (C : Succession) : Bool := C.conditions.all (·.2)

/-- `Succession.Checked` from what is computed, the runs of the code and the proof about the specifications. -/
theorem Succession.passes_sound {C : Succession} (h : C.passes = true) (base : C.base.Checked) (next : C.new.Runtime)
    (single : C.mover.Single (C.upgrade.mover C.keep)) (sound : C.upgrade.Sound C.new.spec) : C.Checked := by
  simp only [Succession.passes,Succession.conditions,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne,ne_eq,beq_iff_eq,Option.isNone_iff_eq_none] at h
  obtain ⟨was,⟨alone,free⟩,other,still,orderly,move,⟨same,unlocked⟩,filled,name,before,after,tidy,typed,seated,seatBefore,seatAfter⟩ := h
  exact ⟨base,was,next,alone,other,still,free,orderly,move,same,filled.imp List.isEmpty_iff.mp List.isEmpty_iff.mp,single,name,unlocked,before,after,tidy,typed,seated,seatBefore,
    seatAfter,sound⟩

/-- What two verified versions prove. `init` creates the second one by itself, and `init'` the first one, which
    can be upgraded to the second. -/
structure VerifiedSuccession (source : String) (v : Spec.Version) (C : Succession) (init : Bytes) (need : Nat)
    (skip : List (List Nat)) (source' : String) (v' : Spec.Version) (init' : Bytes) (need' : Nat) : Prop where
  source : Spec.version source = .ok v
  host : v.host = C.new.spec
  upgrade : v.upgrade.map (·.host v.blank) = some C.upgrade
  /-- The second version, if it is created and not reached by an upgrade. -/
  own : Open.Guarantee (C.new.alone init need)
  reasons : C.new.Reasons skip
  first : Spec.version source' = .ok v'
  /-- The first version, with the tables that the second one adds. They are empty as long as the first one runs. -/
  was : v'.host.wider v.blank = C.old.spec
  gate : v'.upgradeable = some C.upgrade.gate
  number : v'.number = C.upgrade.number
  /-- Every history from the creation of the first version on, with an upgrade at any time. -/
  guarantee : C.Guarantee init' need'

namespace Verify
open Lean Meta Elab Command Term

deriving instance ToExpr for Spec.Upgradeable
deriving instance ToExpr for Spec.Carried
deriving instance ToExpr for Spec.Upgrade
deriving instance ToExpr for Spec.Version

def versions (source : String) (v : Spec.Version) : Bool :=
  match Spec.version source with
  | .ok w => decide (w = v)
  | .error _ => false

theorem versions_ok {source : String} {v : Spec.Version} (h : versions source v = true) :
    Spec.version source = .ok v := by
  unfold versions at h
  split at h
  · next e => rw [e,of_decide_eq_true h]
  · cases h

/-- `core_version v := source` parses an approved source with its upgrades and states that it did. -/
elab "core_version " name:ident " := " source:ident : command => do
  let full := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let src ← realizeGlobalConstNoOverloadWithInfo source
    let text ← evalAs String (.const ``String []) (.const src [])
    match Spec.version text with
    | .error e => throwErrorAt source "the specification does not parse: {e}"
    | .ok v => discard <| define full (.const ``Spec.Version []) (toExpr v)
  let parsed := mkIdent (name.getId ++ `parsed)
  elabCommand (← `(theorem $parsed : Spec.version $source = .ok $name := Verify.versions_ok (by native_decide)))

/-- Why the conditions of `Replaceable.passes` fail, for the reader. -/
private def faults (B : Replaceable) (steps : Nat) : List String :=
  (if B.old.fronts B.code B.number then [] else ["the code begins with the prologue of its version, and nothing else enters it"]) ++
  (if Sound.arrives B.old B.sig 59 B.cost steps then [] else [s!"{B.sig} ends in the hand-over, and no other method does"])

/-- The parts that every certificate with this version needs: its runs, its creation and the conditions of the
hand-over. `B` is the name of the record. -/
def Session.renews (s : Session) (B init : Name) (code : Bytes) (need : Nat) : TermElabM Unit := do
  let root := s.root
  let base ← evalAs Replaceable (.const ``Replaceable []) (.const B [])
  if s.calls then
    s.owe {reason := "unsupported", method := none, path := "", pc := 0, goal := "a contract that can be upgraded calls no others and has no loops"}
      m!"a contract with calls or loops cannot be upgraded yet"
    s.settle
  for goal in faults base fuel do
    s.owe {reason := "condition", method := none, path := "prologue", pc := 0, goal} m!"not proved: {goal}"
  let whole ← define (root ++ `whole) (.const ``Package []) (← mkAppM ``Replaceable.whole #[.const B []])
  let P := base.whole
  unless decide (P.Affordable code need) do
    s.owe {reason := "gas", method := none, path := "", pc := 0, goal := "the claims fit a transaction"}
      m!"a claimed gas bound does not fit the limit of {P.block}"
  let made ← Session.open_ (root ++ `creation) s.ref (root ++ `whole) []
  try made.creation (root ++ `built) init code need catch e =>
    if hence.core.first.get (← getOptions) then throw e else logException e
  s.runtime (root ++ `runtime) false
  made.settle
  s.settle
  prove (root ++ `affordable) (← mkAppM ``Package.Affordable #[whole,.const init [],mkNatLit need]) (← `(by native_decide))
  prove (root ++ `wire) (← mkEq (← mkAppM ``Abi.static #[s.spec]) (.const ``Bool.true [])) (← `(by native_decide))
  prove (root ++ `passes) (← mkEq (← mkAppM ``Replaceable.passes #[.const B [],mkNatLit fuel]) (.const ``Bool.true []))
    (← `(by native_decide))
  prove (root ++ `checked) (← mkAppM ``Replaceable.Checked #[.const B []])
    (← `(Replaceable.passes_sound $(global (root ++ `passes)) $(global (root ++ `runtime))))

/-- `core_successor c for p from init within need` is `core_certificate` for a version that replaces another one.
The proof about both versions needs `p.Runtime` too, which is `c.runtime.closed`. -/
elab "core_successor " name:ident " for " pkg:ident " from " init:ident " within " need:num : command =>
  liftTermElabM <| unhurried do
    let root := (← getCurrNamespace) ++ name.getId
    let s ← Session.open_ root name (← realizeGlobalConstNoOverloadWithInfo pkg) []
    let init ← realizeGlobalConstNoOverloadWithInfo init
    let code ← evalAs Bytes (.const ``EVM.Bytes []) (.const init [])
    if s.calls then
      s.owe {reason := "unsupported", method := none, path := "", pc := 0, goal := "a version that replaces another one calls no others and has no loops"}
        m!"a contract with calls or loops cannot replace another version yet"
      s.settle
    s.certify init code need.getNat #[] (closed := true)
    audit root

/-- `core_replaceable c for B from init within need` proves the guarantee of a version that can be replaced. -/
elab "core_replaceable " name:ident " for " rec_:ident " from " init:ident " within " need:num : command =>
  liftTermElabM <| unhurried do
    let root := (← getCurrNamespace) ++ name.getId
    let B ← realizeGlobalConstNoOverloadWithInfo rec_
    let init ← realizeGlobalConstNoOverloadWithInfo init
    let code ← evalAs Bytes (.const ``EVM.Bytes []) (.const init [])
    let need := need.getNat
    discard <| define (root ++ `package) (.const ``Package []) (← mkAppM ``Replaceable.old #[.const B []])
    let s ← Session.open_ root name (root ++ `package) []
    s.renews B init code need
    -- the constructor is the same for the masked code
    discard <| define (root ++ `constructor) (.const ``Spec.Method []) (toExpr s.P.spec.creation)
    s.explain (root ++ `reasons)
    prove root (← mkAppM ``Replaceable.Guarantee #[.const B [],.const init [],mkNatLit need])
      (← `(Replaceable.Certificate.guarantee ⟨$(global (root ++ `checked)),Package.Built.constructor $(global (root ++ `built)),
        $(global (root ++ `affordable)),$(global (root ++ `wire))⟩))
    audit root

/-- `core_move m := version` defines the specification of the change that the upgrade of a version makes, with
`m.upgrade`, `m.keep` and `m.old`, the first version with the new tables. -/
elab "core_move " name:ident " := " version:ident : command => liftTermElabM do
  let full := (← getCurrNamespace) ++ name.getId
  let v ← evalAs Spec.Version (.const ``Spec.Version []) (.const (← realizeGlobalConstNoOverloadWithInfo version) [])
  let some u := v.upgrade | throwErrorAt version "{v.spec.name} upgrades nothing"
  let u := u.host v.blank
  discard <| define (full ++ `old) (.const ``Core.Spec []) (toExpr u.old)
  discard <| define (full ++ `upgrade) (.const ``Spec.Upgrade []) (toExpr u)
  discard <| define (full ++ `keep) (toTypeExpr (List String)) (toExpr u.keeps)
  discard <| define full (.const ``Core.Spec []) (toExpr (u.move u.keeps))

/-- Proves `Package.Single P m` for the only method of a package. Other calldata does not matter. -/
def Session.single (s : Session) (name : Name) : TermElabM Unit := do
  let [m] := s.P.spec.methods | throwErrorAt s.ref "one method"
  let w := Exec.Way.method m
  let method := s.root ++ `method
  let flow := s.root ++ `flow
  let E ← define method (.const ``Spec.Method []) (toExpr m)
  let title := s!"{m.canonical}, change of the storage"
  s.cases title flow method E false fun σ => mkApp3 (.const ``Exec.called []) s.package E σ
  match Exec.listed s.P.text fuel (w.route s.P.spec).start with
  | .error e => s.owe {reason := refusal e, method := some m.canonical, path := "", pc := 0, goal := e} m!"{title}: the code cannot be followed, {e}"
  | .ok leaves =>
    let (part,proof) ← s.paths 0 title (some m.canonical) leaves (w.doors s.P) (w.claim s.P) 0
      (fun l => if l.plain && l.owed.isNone && l.state.sent.isEmpty then none else some "the path makes no call and writes no transient storage")
      (fun leaf low => return mkAppN (.const ``Exec.Condition []) #[s.package,mkApp (.const ``Exec.Way.method []) E,leaf,low])
      fun leaf low l => some <| path {
        package := s.package, spec := s.P.spec, leaf := leaf, low := low, method := method
        flow := flow, kind := l.kind, inputs := m.inputs, words := s.P.words, computed := s.P.recipes}
    s.settle
    let part ← define (name ++ `part) (.const ``Exec.Part []) part
    theorem_ (name ++ `paths) (← inferType proof) proof
    prove (name ++ `checked) (← mkEq (← mkAppM ``Package.checkOne #[s.package,E,mkNatLit fuel,part]) (.const ``Bool.true []))
      (← `(by native_decide))
    prove name (← mkAppM ``Package.Single #[s.package,E])
      (← `(let ⟨size,only,bare,typed,explored⟩ := Package.checkOne_sound $(global (name ++ `checked)) $(global (name ++ `paths))
        ⟨size,only,bare,typed,explored⟩))
  s.settle

end Verify
end Hence.Core
