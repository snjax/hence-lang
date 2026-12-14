import PoolModel

namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (StorageRep Custody Committed arg)
open FormalEVM.DSL.Examples.V1 (seedPlan seeded seed_iff)
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

variable {ka kb : Token.Scope} {s t : State} {z a b : DSL.State}
  {data : ByteArray} {st : Storage.State}

def sender (s : State) := s.executionEnv.source.val
def amount (s : State) := arg (Pure.input s) 4
def limit (s : State) := arg (Pure.input s) 36

theorem amount_lt (s : State) : amount s < 2^256 := read_lt 32 _
theorem limit_lt (s : State) : limit s < 2^256 := read_lt 32 _
theorem user (s : State) : sender s < 2^160 := s.executionEnv.source.isLt

theorem Agreement.seed (h : Agreement ka kb s z a b) (mounted : Mounted s)
    (empty : (Slots.project s).current 1 = 0)
    (good : seedCheck s) (rw : s.executionEnv.perm = true) :
    Step s .seed z (seedPlan (sender s) (amount s) (limit s)).toOutcome
      (seeded (sender s) (amount s) (limit s)) := by
  have fresh : z = DSL.empty := by
    rw [h.rep.issued,V1.packedReserves] at empty
    rcases V1.shape h.valid.pool with e | ⟨_,active⟩
    · exact e
    have pos := active.shares_pos
    omega
  have other : sender s ≠ 256 := by
    have bad := good.1.symm
    simp only [Slots.env,mounted.self] at bad
    exact bad
  rw [fresh,Step,inputs,rw]
  exact (seed_iff (user s) other (amount_lt s) (limit_lt s) good.2.2 good.2.1).mpr ⟨rfl,rfl⟩

end FormalEVM.Bridge.ERC20.Pool
