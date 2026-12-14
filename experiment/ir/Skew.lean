import ir.Surface
import ir.Raw

namespace IR.Pool.Skew
set_option maxRecDepth 240000
set_option maxHeartbeats 130000000

def env : View.World :=
  { world with input := getDy 1 0 (11994*10^6)
               storage := fun k => if k = hash1 then y else world.storage k }

def raw := View.invoke rawRows env [6562,7694] 6000
def macroRun := View.invoke rows env [6562,7694] 6000

theorem rawFromStart : raw = .ok quoted [v0,d0] := by decide +kernel
theorem compiled : macroRun = .ok quoted [v0,d0] := by decide +kernel

-- Read all arguments of the relation from storage / calldata, independently
-- of the operations chosen by the optimizer, including both rounding steps.
def conforms (ε : Tolerance) (q : Nat) : Prop :=
  allows (env.storage (hash1+1) * Curve3Pool.unit 1) (env.storage hash1)
    (env.storage (hash1+2) * Curve3Pool.unit 2)
    (env.input.load 68 * Curve3Pool.unit 1) (env.storage 2) q ε

theorem parameters : env.input.sig = 0x5e0d443f ∧ env.input.size = 100 ∧
    env.input.load 4 = 1 ∧ env.input.load 36 = 0 ∧ env.input.value = 0 ∧
    env.storage 6 * 3 = 6000 ∧ env.storage 7 * 3 = 6000 ∧
    env.input.load 68 * Curve3Pool.unit 1 = dx := by decide +kernel

theorem violation :
    emit (rawRows.flatMap Prod.snd) = plan.runtime ∧ View.layout 0 rawRows = true ∧
    raw = macroRun ∧
    ∃ q trace, raw = .ok q trace ∧ ¬ conforms ⟨1,0⟩ q ∧ conforms ⟨2,0⟩ q :=
  ⟨rawCode.trans runtime_emitted.symm,rawOffsets,rawFromStart.trans compiled.symm,
    quoted,_,rawFromStart,noWitness,two⟩
end IR.Pool.Skew
