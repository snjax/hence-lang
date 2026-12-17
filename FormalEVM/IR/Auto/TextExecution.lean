import FormalEVM.IR.Auto.TextRefinement

/-! Exact execution contract for paired text writes. No bytecode-specific
    expression for the new storage or instruction positions is an input.
    A child outside the execution model is distinguished from a revert. -/
namespace FormalEVM.IR.Auto.Dynamic
open World World.Execution World.Calls
attribute [local irreducible] EVM.read DSL.Bounded.number run
set_option maxRecDepth 1200
set_option maxHeartbeats 300000

variable {scope : Type} {p : TextSource scope} {l : TextLayout} {effect : Writer.Effect}
  {meter : Writer.Meter} {code : Bytes} {accepts : EVM.Input → Prop}
  {start price fee pc dst : Nat} {name : String}

/-- A reply that cannot authorize a write produces a typed DSL failure.
    This also covers a depth refusal, whose decoded response is reverted. -/
def TextSource.Rejects (p : TextSource scope) : Prop :=
  ∀ (s : DSL.State) (x y : Bytes) (caller : Address) (ro : Bool) (r : DSL.Reply),
    p.valid s → x.length ≤ p.left → y.length ≤ p.right →
    r ≠ .returned caller.val ∨ ro = true →
    p.program.write p.action.method.name [.text x,.text y]
      {sender := caller.val,read := s,static := ro} [r]
      ⟨.failure (if r ≠ .returned caller.val then .empty else .staticViolation),
        [.call (p.target s) p.owner [] .abi .closed r]⟩ s

def TextSource.Step (p : TextSource scope) (effect : Writer.Effect) (j : State)
    (f : Frame) (price fee : Nat) (meter : Writer.Meter) (ys : List Nat)
    (target : Address) : Prop :=
  let cost := prefixCost j f price fee p.key
  ∃ q : Process, q.env = {f with gas := f.gas-cost} ∧
    q.journal = (prepared j f p.key cost).journal ∧ q.observations = [] ∧
    if f.gas < cost then run j f = some ⟨j,.exception,0,[]⟩
    else QueryReceipt j q target (payload p.owner) ys effect meter (run j f)

def TextSource.ExecutionLaw (p : TextSource scope) (effect : Writer.Effect)
    (code : Bytes) (accepts : EVM.Input → Prop) (price fee : Nat) (meter : Writer.Meter) : Prop :=
  ∀ (live : scope) (s : DSL.State) (j : State) (f : Frame), p.valid s →
    p.rep live (project j f.owner) s → World.Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = code → accepts (Pure.input f) →
    match stack (f.data.drop 4) [⟨0,p.left⟩,⟨32,p.right⟩] [] with
    | none => ∃ k, run j f = some (if f.gas < k then ⟨j,.exception,0,[]⟩
        else ⟨j,.reverted [],f.gas-k,[]⟩)
    | some ys =>
      ∃ (a b : Slice) (target : Address),
        Field.get ⟨0,p.left⟩ (f.data.drop 4) = some a ∧
        Field.get ⟨32,p.right⟩ (f.data.drop 4) = some b ∧
        target.val = p.target s ∧
        p.Step effect j f price fee meter ys target

attribute [local irreducible] QueryReceipt Field.get stack FrameResult prefixCost

theorem TextSource.execute (binding : p.Bound l)
    (reader : Installed code accepts start price (fields p.action.params))
    (w : InstalledWrites code accepts p.action name p.owner p.key price fee pc dst effect meter)
    : p.ExecutionLaw effect code accepts price fee meter := by
  unfold ExecutionLaw
  intro live s j f valid rep native img accept
  cases decoded : stack (f.data.drop 4) [⟨0,p.left⟩,⟨32,p.right⟩] [] with
  | none =>
    have invalid := reader j f native img accept
    rw [binding.params,decoded] at invalid
    unfold FrameResult at invalid
    exact invalid
  | some ys =>
    have pars := decoded
    rw [← binding.params] at pars
    let target : Address := ⟨p.target s,binding.owner valid⟩
    obtain ⟨q,_,_,env,_,pre,trace,_,h⟩ :=
      w.2.2 j f native img accept ys pars target (binding.stored rep)
    obtain ⟨a,b,fa,fb,_⟩ := pairStack decoded
    exact ⟨a,b,target,fa,fb,rfl,q,env,pre,trace,h⟩

structure TextSource.Complete (p : TextSource scope) (l : TextLayout)
    (code : Bytes) (accepts : EVM.Input → Prop) (price fee : Nat) (meter : Writer.Meter) : Prop where
  success : p.Success code accepts
  errors : p.Rejects
  execution : ∃ e, l.Matches e p.left p.right ∧ p.ExecutionLaw e code accepts price fee meter

end FormalEVM.IR.Auto.Dynamic
