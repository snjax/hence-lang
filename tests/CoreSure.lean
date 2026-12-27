import Hence.Core.Theory.Settle
import Hence.Core.Theory.Duties
import Hence.Core.Theory.Import
import Hence.Core.Spec.Prove

/-! No call that the requires allow gets stuck at an invariant, at a clash of two updates or at a `?`. -/
open Hence.Core Hence.Core.Spec Lean Meta Elab Term
abbrev LExpr := Lean.Expr

hence_import Filled from "core/theorems/Filled.hence"
hence_import Swapped from "core/theorems/Swapped.hence"
hence_import TradedVault as Vault from "core/theorems/TradedVault.hence"
hence_import ProductPoolRoundedUp as Up from "core/theorems/ProductPoolRoundedUp.hence"

/-! ### The obligations in the words of the source -/
hence_duties Filled
/-- info: Filled.Duties.step_solved : Filled.Duties → Filled.step.solved -/
#guard_msgs in #check @Filled.Duties.step_solved
/-- info: Filled.sure_if : Filled.Duties → Filled.spec.Sure -/
#guard_msgs in #check @Filled.sure_if

hence_duties Swapped
example : Swapped.swap.clear := by intro a c x y valid real ⟨h,no⟩; simp_all
-- One client for both assigns twice, so there is no proof for `blind`.
example : ¬ Swapped.blind.clear := by
  intro h
  exact h ⟨fun _ => 0,0⟩ ⟨0,0,0,0,0⟩ 1 1 (by simp [Swapped.Valid]) (by constructor <;> simp) (by simp [Swapped.blind.clash])

/-! ### From the proofs of the engine to the theorem -/
#guard unclear Filled.spec == [("step(uint256)","a ? in the state gets its value from the invariants")]
#guard (unclear Swapped.spec).map (·.1) == ["swap(address,address)","blind(address,address)"]
#guard clear Vault.spec && even Vault.spec && (unclear Vault.spec).isEmpty
#guard !clear Filled.spec

def proofs (p : Hence.Core.Spec) (root : Name) : TermElabM (Array LExpr × List String) := do
  let mut proofs := #[]
  let mut opens := []
  for i in List.range (Spec.allEntries p).length do
    match ← Prove.keeps (root ++ .mkSimple s!"{i}") p i with
    | some (_,.ok h) => proofs := proofs.push h
    | some (entry,.error _) => opens := opens ++ [entry]
    | none => throwError "no entry {i}"
  return (proofs,opens)

run_elab withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let (hs,opens) ← proofs Vault.spec `_vault
  unless opens.isEmpty do throwError "{opens}"
  discard <| Theory.sure `Vault.kept Vault.spec (mkConst `Vault.spec) hs
/-- info: Vault.kept : Vault.spec.Sure -/
#guard_msgs in #check @Vault.kept

-- The bug that the invariant of the source hides
run_elab withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let (_,opens) ← proofs Up.spec `_up
  unless opens == ["back(uint256)"] do throwError "{opens}"
-- No proof for a source that is not clear, whatever the entries say
run_elab do
  let refused ← try discard <| Theory.sure `Filled.kept Filled.spec (mkConst `Filled.spec) #[]; pure false catch _ => pure true
  unless refused do throwError "Filled"

/-! ### Two updates that only a `require` keeps apart -/
hence_import Apart from "core/theorems/Apart.hence"
hence_duties Apart
run_elab withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let (hs,opens) ← proofs Apart.spec `_apart
  unless opens.isEmpty do throwError "{opens}"
  discard <| Theory.sure `Apart.kept Apart.spec (mkConst `Apart.spec) hs `Apart
  let refused ← try discard <| Theory.sure `Apart.none Apart.spec (mkConst `Apart.spec) hs; pure false catch _ => pure true
  unless refused do throwError "without hence_duties"
-- In `blind` the keys can be the same, although every invariant is kept.
run_elab withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let (hs,opens) ← proofs Swapped.spec `_swapped
  unless opens.isEmpty do throwError "{opens}"
  let refused ← try discard <| Theory.sure `Swapped.kept Swapped.spec (mkConst `Swapped.spec) hs `Swapped; pure false catch _ => pure true
  unless refused do throwError "blind"
/-- info: Apart.kept : Apart.spec.Sure -/
#guard_msgs in #check @Apart.kept

/-! ### A call with a window stores the first write before the second one -/
hence_import RootAfter as Root from "core/small/RootAfter.hence"
#guard clear Root.spec

/-! A method that writes nothing keeps the invariants without a proof about them. A write in a branch or in a transition counts. -/
hence_import Quiet from "core/theorems/Quiet.hence"
/-- info: [("constructor", false), ("left()", true), ("look(uint256)", true), ("maybe(bool)", false), ("hidden()", false)] -/
#guard_msgs in
#eval (Spec.allEntries Quiet.spec).zipIdx.map fun (x,i) => (x.1,Spec.still Quiet.spec i)
