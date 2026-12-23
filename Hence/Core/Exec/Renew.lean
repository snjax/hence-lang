import Hence.Core.Exec.Verify
import Hence.Core.Sound.Upgrades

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
    match Exec.exec (.ofBytes P.runtime) steps (w.route P.spec).start with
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

/-- `core_replaceable c for B from init within need` proves the guarantee of a version that can be replaced. -/
elab "core_replaceable " name:ident " for " rec_:ident " from " init:ident " within " need:num : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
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

end Verify
end Hence.Core
