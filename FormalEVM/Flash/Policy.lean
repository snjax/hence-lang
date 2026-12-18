import FormalEVM.Flash.Guard

namespace FormalEVM.Flash
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- The EVM encoding of the dynamic callback scope. All out-of-range
    words are closed, even if they have a nonzero low address. -/
def scope (lock : Nat) : DSL.Callback.Scope :=
  if lock = 0 then .idle else if lock < 2^160 then .active "flash" lock else .sealed

def Permitted (windows : List DSL.Callback.Window) (lock : Nat) (f : Frame) (m : Method) :=
  Decodes m (Pure.input f) ∧
    DSL.Callback.Permits windows (signature m) f.sender.val f.readOnly (scope lock)

theorem policy_iff (lock : Nat) (f : Frame) (m : Method) :
    Allowed lock f m ↔ Permitted DSL.Examples.Flash.windows lock f m := by
  have outside : ¬ lock < 2^160 → f.sender.val ≠ lock :=
    fun big eq => big (eq ▸ f.sender.isLt)
  by_cases z : lock = 0 <;> by_cases small : lock < 2^160 <;> cases m <;>
    simp [Allowed,Permitted,Gate,scope,signature,DSL.Callback.Permits,DSL.Examples.Flash.windows,
      z,small,and_comm] <;> exact fun _ eq => (outside small eq).elim

/-- A valid source table, its exact relation to the gate, and its
    enforcement at bytecode entry for arbitrary calldata, context and gas. -/
structure PolicySpec (runtime : EVM.Bytes) (windows : List DSL.Callback.Window) : Prop where
  checked : DSL.Callback.valid windows DSL.Examples.Flash = true
  matchGate : ∀ lock f m, Allowed lock f m ↔ Permitted windows lock f m
  refused : ∀ {j : State} {f : Frame}, precompile f.codeAt = false →
    j.ledger.code f.codeAt = runtime →
    (∀ m, ¬ Permitted windows (phaseWord j f) f m) → Refused j f
  admitted : ∀ {j : State} {f : Frame} {m : Method}, j.ledger.code f.codeAt = runtime →
    Permitted windows (phaseWord j f) f m →
    Straight (start j f) (entryCost m) (beginBody j f m) ∧
    (m ≠ .fees → phaseWord (beginBody j f m).journal (beginBody j f m).env = closed)

theorem policy : PolicySpec code DSL.Examples.Flash.windows :=
  ⟨by decide +kernel,policy_iff,
    fun native installed no => rejected native installed fun m ok => no m ((policy_iff _ _ _).mp ok),
    fun installed ok => ⟨enter installed ((policy_iff _ _ _).mpr ok),lockedBeforeEffects⟩⟩

end FormalEVM.Flash
