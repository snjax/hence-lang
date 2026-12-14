import FormalEVM.Registry.Binding
import FormalEVM.Registry.Execution
import FormalEVM.Registry.Creation

/-! Certificate consumed by the literal Python linker. The installation
    hypothesis concerns the selected code address, so a caller cannot
    substitute an unexamined registry at the same ABI. -/
namespace FormalEVM.Registry
open World World.Execution

structure Certified (c : Config) (init rt : EVM.Bytes) : Prop where
  valid : c.Valid
  initial : init = c.creation
  runtime : rt = c.runtime
  deployed : Proof.Deployment.Price c.program.base.contract init rt
    (EVM.Deployment.base init) c.total
  exactRun : ∀ {j : State} {f : Frame}, j.ledger.code f.codeAt = rt →
    Calls.precompile f.codeAt = false → run j f = execute c j f
  lookup : ∀ {j : State} {f : Frame}, j.ledger.code f.codeAt = rt →
    Calls.precompile f.codeAt = false → ∀ token : Address,
    f.data = Exchange.Factory.query token → f.value = 0 →
    run j f = some (if f.gas < 130 then ⟨j,.exception,0,[]⟩ else
      ⟨j,.returned (EVM.write 32 (c.lookup token.val).val),f.gas-130,[]⟩)
  checked : c.program.valid = true
  read : ∀ {a : DSL.Ambient} {token : Nat}, token < 2^160 → ∀ sender : Address,
    ∀ ro : Bool, a.Valid → a.value = 0 →
    c.program.admits (.named "getExchange") a (ctx token sender DSL.empty ro) []
      ⟨.success [(c.lookup token).val],[]⟩ DSL.empty
  setup : ∀ {a : DSL.Ambient} {token : Nat}, token < 2^160 → ∀ sender : Address,
    ∀ ro : Bool, a.Valid → a.value = 0 → (c.lookup token).val ≠ 0 → ∀ ex,
    c.program.admits (.named "setup") a (ctx token sender DSL.empty ro) [answer ex]
      (plan (c.lookup token) token ex).toOutcome DSL.empty
  denied : ∀ {a : DSL.Ambient} {token : Nat}, token < 2^160 → ∀ sender : Address,
    ∀ ro : Bool, a.Valid → a.value = 0 → (c.lookup token).val = 0 →
    c.program.admits (.named "setup") a (ctx token sender DSL.empty ro) []
      ⟨.failure .empty,[]⟩ DSL.empty

theorem certify {c : Config} {init rt : EVM.Bytes} (valid : c.Valid)
    (initial : init = c.creation) (runtime : rt = c.runtime) :
    Certified c init rt := by
  subst init rt
  exact ⟨valid,rfl,rfl,deployment c,correct valid,getExchange valid,c.valid,
    fun clean sender ro well free => readSpec clean sender ro well free,
    fun clean sender ro well free => setupSpec clean sender ro well free,
    fun clean sender ro well free => deniedSpec clean sender ro well free valid⟩

end FormalEVM.Registry
