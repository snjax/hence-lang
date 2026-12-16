import FormalEVM.IR.Auto.Steps

namespace FormalEVM.IR.Auto
open EVM

/-- Frame properties transported by every dispatch strategy. -/
abbrev Postcondition := DSL.Method → Input → Storage.Env → Storage.State → Prop

def Routed (d : DSL.Contract) (l : Layout) (c : Bytes) (post : Postcondition) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State), e.Valid → Good d l s →
    ((∀ m ∈ d.methods, ¬StaticABI.Decodes m i) ∧ Finished c i e s 500 true [] s) ∨
    (∃ m ∈ d.methods, StaticABI.Decodes m i ∧
      (∀ n ∈ d.methods, StaticABI.Decodes n i → m = n) ∧ post m i e s)

def Handles (d : DSL.Contract) (c : Bytes) (l : Layout) (post : Postcondition)
    (m : DSL.Method) (pc : Nat) (stack : Input → List Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (s : Storage.State), e.Valid → Good d l s →
    StaticABI.Decodes m i → Reached c i e s 235 ⟨pc,stack i,[]⟩ s → post m i e s

theorem Handles.named {d : DSL.Contract} {c l} {m : DSL.Method} {pc stack}
    (valid : d.valid = true) (found : d.method m.name = some m)
    (body : Handles d c l (fun n i e s => ∃ t r, Refines d l c n i e s t r) m pc stack) :
    Handles d c l (Named d l c) m pc stack := by
  intro i e s env good dec start
  obtain ⟨_,_,ok⟩ := body i e s env good dec start
  exact ok.named valid found env good

end FormalEVM.IR.Auto
