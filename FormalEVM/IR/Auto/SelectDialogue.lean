import FormalEVM.DSL.Fixed.Describe
import FormalEVM.IR.Auto.Classification

/-! Use selector uniqueness from the actual certified router. Unfold only the
chosen source endpoint. No hashing or comparison of method bodies is needed. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed FrameProof Lean.Parser.Tactic

namespace Coverage

theorem Complete.dialogue {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {a : σ} {j : State} {f : World.Frame} {d : Endpoint σ} {tr : Transcript}
    (ok : Complete c p encode events ds gs)
    (hit : Hit f d) (mem : d ∈ ds)
    (success : ∃ e ∈ ds, Hit f e ∧ Allows f e ∧ ∃ r, Dialogue.Shape (Remote.program e a j f) tr r) :
    Allows f d ∧ ∃ r, Dialogue.Shape (Remote.program d a j f) tr r := by
  obtain ⟨e,hm,sel,body⟩ := success
  cases ok.unique mem hm (hit.symm.trans sel)
  exact body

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
macro "select_dialogue " result:rcasesPatLo "," details:ident " using " cert:term:max hit:term:max
    steps:term:max "[" rules:ident,* "]" : tactic =>
  `(tactic| (
    have path := (Coverage.Complete.dialogue $cert $hit (List.getElem_mem _) $steps).2
    obtain ⟨$result, facts⟩ := path
    describe_selected [$[$rules:ident],*] at facts
    have $details := facts
    clear facts))

end FormalEVM.IR.Auto
