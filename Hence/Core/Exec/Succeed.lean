import Hence.Core.Exec.Renew
import Hence.Core.Spec.Compare
import Hence.Core.Spec.Prove

/-! Certificates of a version that replaces another one.

`core_upgrade` proves what the two specifications alone have to satisfy. The
duties are listed by `Spec.Upgrade.duties`, and each of them is a rule about the
states of the first version. -/
namespace Hence.Core
open EVM (Bytes)

namespace Verify
open Lean Meta Elab Command Term

/-- A duty that is not proved. -/
structure Undone where
  duty : Spec.Duty
  /-- Numbers of the old state and the call that break it, if some were found. -/
  example? : Option (List (String × Nat) × List (String × Option Nat × Option Nat)) := none
  why : String

def Undone.message (x : Undone) : String :=
  let example_ := match x.example? with
    | none => ""
    | some (call,state) =>
      let rows := call.map (fun (x : String × Nat) => s!"{x.1} = {x.2}") ++
        state.filterMap fun (x : String × Option Nat × Option Nat) => x.2.1.map fun v => s!"{x.1} = {v}"
      s!" for {", ".intercalate rows}"
  s!"line {x.duty.line}, not proved: {x.duty.text}. {x.why}{example_}"

/-- Proves `Upgrade.Sound U N` as `root`. `U` and `N` are constants with these values. -/
def upgrades (root : Name) (u : Spec.Upgrade) (new : Core.Spec) (U N : Expr) : TermElabM (List Undone) := do
  let old ← define (root ++ `old) (.const ``Core.Spec []) (toExpr u.old)
  let mut undone := []
  let mut rules : List (Spec.Rule × Expr) := []
  for d in u.duties new do
    let some r := d.rule | undone := undone ++ [⟨d,none,"Nobody can say yet what it means in the old state: it reads a table that starts empty, searches for a number, or the two views have different arguments"⟩]; continue
    if r.plain || (rules.lookup r).isSome then continue
    if r == .holds (.lit 0) then undone := undone ++ [⟨d,none,"It is wrong"⟩]; continue
    match ← Prove.restful (root ++ .mkSimple s!"duty{rules.length}") u.old old r d.line d.text with
    | .ok proof => rules := rules ++ [(r,proof)]
    | .error os =>
      let o := os.find? (·.example?.isSome) |>.getD os[0]!
      undone := undone ++ [⟨d,o.example?,if o.example?.isSome then "It is wrong" else o.text⟩]
  unless undone.isEmpty do return undone
  let rs ← define (root ++ `rules) (toTypeExpr (List Spec.Rule)) (toExpr (rules.map (·.1)))
  prove (root ++ `all) (← mkEq (← mkAppM ``Spec.Upgrade.covered #[U,N,rs]) (.const ``Bool.true [])) (← `(by native_decide))
  let mut done ← mkAppM ``Spec.rested_nil #[old]
  for (r,h) in rules.reverse do
    done ← mkAppM ``Spec.rested_cons #[toExpr r,h,done]
  let type ← mkAppM ``Spec.Upgrade.Sound #[U,N]
  theorem_ root type (← mkAppM ``Spec.Upgrade.sound_of #[rs,.const (root ++ `all) [],done])
  return []

/-- `core_upgrade proved := version` proves what the specifications of an upgrade have to satisfy, without any code. -/
elab "core_upgrade " name:ident " := " version:ident : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    let root := (← getCurrNamespace) ++ name.getId
    let v ← evalAs Spec.Version (.const ``Spec.Version []) (.const (← realizeGlobalConstNoOverloadWithInfo version) [])
    let some u := v.upgrade | throwErrorAt version "{v.spec.name} upgrades nothing"
    let u := u.host v.blank
    let U ← define (root ++ `upgrade) (.const ``Spec.Upgrade []) (toExpr u)
    let N ← define (root ++ `new) (.const ``Core.Spec []) (toExpr v.host)
    let undone ← upgrades root u v.host U N
    for x in undone do logErrorAt name x.message
    if undone.isEmpty then audit root; logInfoAt name m!"hence-upgrade proved"

/-- `core_succession c for C from init within need after runtime sound` proves the guarantee of two versions. `runtime`
says that the second version runs as specified, and `sound` that the specifications fit together. `init` creates the
first version. -/
elab "core_succession " name:ident " for " rec_:ident " from " init:ident " within " need:num " after " next:ident sound:ident : command =>
  liftTermElabM <| withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
    let root := (← getCurrNamespace) ++ name.getId
    let B ← realizeGlobalConstNoOverloadWithInfo rec_
    let init ← realizeGlobalConstNoOverloadWithInfo init
    let code ← evalAs Bytes (.const ``EVM.Bytes []) (.const init [])
    let need := need.getNat
    let C := Expr.const B []
    let version ← evalAs Succession (.const ``Succession []) C
    discard <| define (root ++ `mover) (.const ``Package []) (← mkAppM ``Succession.mover #[C])
    let mover ← Session.open_ (root ++ `move) name (root ++ `mover) []
    for (text,holds) in version.conditions do
      unless holds do
        mover.owe {reason := "condition", method := some version.sig, path := "upgrade", pc := 0, goal := text} m!"not proved: {text}"
    unless World.Execution.Coverage.localOnly version.new.runtime do
      mover.owe {reason := "unsupported", method := some version.sig, path := "upgrade", pc := 0, goal := "an instruction of the second version that could remove or replace its code"}
        m!"the second version has an instruction that could remove or replace its code"
    unless decide version.Affordable do
      mover.owe {reason := "gas", method := some version.sig, path := "upgrade", pc := 0, goal := "the upgrade and all methods after it fit a transaction"}
        m!"the calls after the upgrade do not fit the limit of {version.old.block}"
    mover.settle
    prove (root ++ `passes) (← mkEq (← mkAppM ``Succession.passes #[C]) (.const ``Bool.true [])) (← `(by native_decide))
    prove (root ++ `prices) (← mkAppM ``Succession.Affordable #[C]) (← `(by native_decide))
    mover.single (root ++ `single)
    discard <| define (root ++ `first ++ `contract) (.const ``Replaceable []) (← mkAppM ``Succession.base #[C])
    discard <| define (root ++ `first ++ `package) (.const ``Package []) (← mkAppM ``Succession.old #[C])
    let s ← Session.open_ (root ++ `first) name (root ++ `first ++ `package) []
    let s := {s with contract := some s.P.spec.name}
    s.renews (root ++ `first ++ `contract) init code need
    let own := fun (n : Name) => global (root ++ `first ++ n)
    prove root (← mkAppM ``Succession.Guarantee #[C,.const init [],mkNatLit need])
      (← `(Succession.Certificate.guarantee ⟨Succession.passes_sound $(global (root ++ `passes)) $(own `checked) $next
          $(global (root ++ `single)) $sound,Package.Built.constructor $(own `built),$(own `affordable),$(own `wire),
        by native_decide,$(global (root ++ `prices)),by native_decide⟩))
    audit root

end Verify
end Hence.Core
