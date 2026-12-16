import FormalEVM.DSL.Fixed.Describe
import FormalEVM.IR.Auto.Classification

/-! Use selector uniqueness from the actual certified router. Unfold only the
chosen source endpoint. No hashing or comparison of method bodies is needed. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed FrameProof Lean.Parser.Tactic

namespace Coverage

theorem selectedDialogue {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {a : σ} {j : State} {f : World.Frame} {d : Endpoint σ} {tr : Transcript}
    (routed : ∃ rows, FixedEntry.Checked c p (ds.map Endpoint.header) rows)
    (hit : Hit f d) (mem : d ∈ ds)
    (success : ∃ e ∈ ds, Hit f e ∧ Allows f e ∧ ∃ r, Dialogue.Shape (Remote.program e a j f) tr r) :
    Allows f d ∧ ∃ r, Dialogue.Shape (Remote.program d a j f) tr r := by
  obtain ⟨e,hm,sel,body⟩ := success
  cases uniqueSelector routed mem hm (hit.symm.trans sel)
  exact body

theorem Complete.dialogue {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {a : σ} {j : State} {f : World.Frame} {d : Endpoint σ} {tr : Transcript}
    (ok : Complete c p encode events ds gs)
    (hit : Hit f d) (mem : d ∈ ds)
    (success : ∃ e ∈ ds, Hit f e ∧ Allows f e ∧ ∃ r, Dialogue.Shape (Remote.program e a j f) tr r) :
    Allows f d ∧ ∃ r, Dialogue.Shape (Remote.program d a j f) tr r :=
  selectedDialogue ok.routed hit mem success

end Coverage

namespace Surface

def word (f : World.Frame) (index : Nat) := read 32 (f.data.drop (4 + 32 * index))

theorem params_words (h : Header) (f : World.Frame) :
    params h (World.Pure.input f) = (List.range' 0 h.layout.length).map (word f) := by
  rw [params, List.range_eq_range']
  rfl

end Surface

macro "describe_selected" "[" rules:ident,* "]" loc:(location)? : tactic =>
  `(tactic| describe_dialogue [Remote.program, Surface.params_words, Header.layout, List.flatMap_cons,
    List.flatMap_nil, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
    $[$rules:ident],*] $[$loc]?)

/-- Extract the typed result and expand only the selected dialogue.
The intermediate shape stays internal so elaboration does not reduce the
entire endpoint before the symbolic rewrites run. -/
macro "select_routed_dialogue " result:rcasesPatLo "," details:ident " using " cert:term:max hit:term:max
    steps:term:max "[" rules:ident,* "]" : tactic =>
  `(tactic| (
    have path := (Coverage.selectedDialogue $cert $hit (List.getElem_mem _) $steps).2
    obtain ⟨$result, facts⟩ := path
    describe_selected [$[$rules:ident],*] at facts
    have $details := facts
    clear facts))

macro "select_dialogue " result:rcasesPatLo "," details:ident " using " cert:term:max hit:term:max
    steps:term:max "[" rules:ident,* "]" : tactic =>
  `(tactic| select_routed_dialogue $result, $details using (Coverage.Complete.routed $cert)
      $hit $steps [$[$rules:ident],*])

open Lean Meta Elab Tactic in
private partial def dialoguePattern (p : Expr) (eqName : Ident) (trail := true) :
    TacticM (TSyntax ``rcasesPatLo) := do
  let p := p.consumeMData
  if trail && p.isAppOf ``Exists && p.appArg!.isLambda then
    let tail ← dialoguePattern p.appArg!.bindingBody! eqName
    return ← `(rcasesPatLo| ⟨_, $tail⟩)
  if p.isAppOf ``And then
    let a := p.appFn!.appArg!.consumeMData
    let b := p.appArg!.consumeMData
    if trail && b.isAppOf ``Eq && a.isAppOf ``Eq &&
        (a.appArg!.isAppOf ``List.cons || a.appArg!.isAppOf ``List.nil) then
      let name ← `(rcasesPatLo| $eqName:ident)
      return ← `(rcasesPatLo| ⟨$name, _⟩)
    let head ← dialoguePattern a eqName false
    let tail ← dialoguePattern b eqName trail
    return ← `(rcasesPatLo| ⟨$head, $tail⟩)
  if !trail then return ← `(rcasesPatLo| _)
  if p.isAppOf ``ite || p.isAppOf ``dite then
    throwError "multiple dialogue branches, use select_dialogue and split the conditional"
  throwError "expected a single explicit dialogue, use select_dialogue to inspect the remaining flow"

open Lean Meta Elab Tactic in
/-- Split just the generated success formula. Its last two facts are the
explicit transcript and the resulting DSL value. A branch has no single
transcript, so leave that case to the caller of `select_dialogue`. -/
elab "unpack_dialogue " facts:ident " as " eqName:ident : tactic => withMainContext do
  let type ← instantiateMVars (← (← getFVarId facts).getType)
  let pattern ← dialoguePattern type eqName
  evalTactic (← `(tactic| rcases ($facts:ident) with $pattern:rcasesPatLo))

macro "open_dialogue " result:rcasesPatLo "," eqName:ident " using " cert:term:max hit:term:max
    steps:term:max "[" rules:ident,* "]" : tactic =>
  `(tactic| (
    select_dialogue $result, facts using $cert $hit $steps [$[$rules:ident],*]
    unpack_dialogue facts as $eqName))

end FormalEVM.IR.Auto
