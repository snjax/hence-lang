import PoolLock
import TokenPair

/-! Compose both child frames and expose the exact entry state of the
    settlement. The children share the transaction and its access sets.
    Neither child can modify the pool account or clear its transient lock. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Pure.Static (price)
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

variable {s u t : State} {p q : Packet} {coin other : AccountAddress} {tail : List UInt256}
  {pc fee fuel : Nat} {out : Result} {st : Storage.State}

structure Preserved (s u : State) : Prop where
  env : u.executionEnv = s.executionEnv
  pool : u.accountMap.get? u.executionEnv.codeOwner = s.accountMap.get? s.executionEnv.codeOwner

theorem Preserved.same (h : Pure.Untouched s u) : Preserved s u :=
  ⟨h.env,by rw [h.accounts,h.env]⟩

theorem Preserved.trans (a : Preserved s t) (b : Preserved t u) : Preserved s u :=
  ⟨b.env.trans a.env,b.pool.trans a.pool⟩

theorem Preserved.locked (a : Preserved s u) (active : lock s = ⟨1⟩) : lock u = ⟨1⟩ := by
  rwa [lock,a.pool]

theorem Preserved.owner (a : Preserved s u) (h : Slots.Mirror s st) :
    Slots.Mirror u (Slots.project u) := Slots.projected (by rw [a.pool]; exact h.existsOwner)

theorem Ready.preserves (h : Ready s p coin other tail) : Preserved s (after p coin tail s) :=
  ⟨rfl,h.isolated.1⟩

/-- The two EIP-150 calls, exact rejection costs, and an arbitrary proved
    postcondition on the remainder of the parent bytecode. -/
def Trace (s : State) (p q : Packet) (coin other : AccountAddress)
    (tail : List UInt256) (pc fee : Nat) (done : State → Result → Prop) (out : Result) : Prop :=
  let a := after p coin tail s
  if gas s < 2 + price s coin then out = .error .OutOfGass
  else if ¬Pass p coin tail s then reject a out
  else if gas a < 41+fee then out = .error .OutOfGass
  else ∃ t, Ready t q other coin tail ∧ Pure.Untouched a t ∧
    gas t = gas a - (41+fee) ∧ t.machineState.pc.toNat = pc ∧
    let b := after q other tail t
    if gas t < 2 + price t other then out = .error .OutOfGass
    else if ¬Pass q other tail t then reject b out
    else if gas b < 41 then out = .error .OutOfGass
    else ∃ u, Pure.Ready V1.code (Pure.input s)
      ⟨pc+17,tail.map UInt256.toNat,write 32 1 ++ q.tail⟩ u ∧
      Pure.Untouched b u ∧ gas u = gas b - 41 ∧ Preserved s u ∧ done u out

theorem Pair.finish {done : State → Result → Prop}
    (h : Pair s p q coin other tail pc fee out) (ready : Ready s p coin other tail)
    (finish : ∀ u k, Preserved s u → Pure.Ready V1.code (Pure.input s)
      ⟨pc+17,tail.map UInt256.toNat,write 32 1 ++ q.tail⟩ u →
      gas u < k → done u (reference u k)) :
    Trace s p q coin other tail pc fee done out := by
  dsimp only [Pair] at h
  dsimp only [Trace]
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  obtain ⟨t,second,same,remGas,pos,h⟩ := h
  refine ⟨t,second,same,remGas,pos,?_⟩
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  obtain ⟨u,k,next,hu,left,budget,rfl⟩ := h
  have keeps := ready.preserves.trans ((Preserved.same same).trans
    (second.preserves.trans (.same hu)))
  exact ⟨u,next,hu,left,keeps,finish u k keeps next budget⟩

end FormalEVM.Bridge.ERC20.Pool
