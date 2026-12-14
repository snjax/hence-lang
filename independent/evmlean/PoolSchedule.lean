import PoolTrace

/-! Connect the first TSTORE with a generic pair of certified token calls.
    The setup overhead and the height/contents of the surviving stack
    are fixed by the instructions of the selected route. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Pure.Client (Span)
open Slots.Token.Runtime (rt)
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

variable {s u : State} {st : Storage.State} {out : Result}
  {cost beginAt extra firstPC secondPC gap : Nat} {payload : List Nat}
  {p q : Packet} {coin other : AccountAddress} {done : State → Result → Prop}

def before (pc : Nat) (p : Packet) (coin : AccountAddress) (payload : List Nat) : Frame :=
  ⟨pc,coin.val::0::28::p.size::0::32::payload,p.memory⟩

def Schedule (s : State) (st : Storage.State) (cost extra firstPC : Nat)
    (p q : Packet) (coin other : AccountAddress) (payload : List Nat)
    (secondPC gap : Nat) (done : State → Result → Prop) (out : Result) : Prop :=
  if gas s < cost+100 then out = .error .OutOfGass
  else if ¬s.executionEnv.perm then out = .error .StaticModeViolation
  else if gas s < cost+100+(24+extra) then out = .error .OutOfGass
  else ∃ u tail, Locked s u st ∧ gas u = gas s - (cost+100+(24+extra)) ∧
    u.machineState.pc.toNat = firstPC ∧ tail.map UInt256.toNat = payload ∧
    Ready u p coin other tail ∧ Trace u p q coin other tail secondPC gap done out

theorem Protected.schedule
    (h : Protected s (Pure.input s) cost beginAt payload st out)
    (path : ∀ t, Locked s t st → Span V1.code (Pure.input s)
      ⟨beginAt+12,t.executionEnv.codeOwner.val::payload,
        write 32 0x23b872dd ++ write 32 t.executionEnv.source.val⟩ extra
      (before firstPC p coin payload))
    (route : Route firstPC p.collect coin other) (sender : s.executionEnv.source = p.sender)
    (pool : p.pool = 256) (height : payload.length ≤ 6)
    (amount : p.amount < modulus ∨ p.amount ∈ payload)
    (connect : ∀ u (tail : List UInt256), u.machineState.pc.toNat = firstPC →
      Pure.input u = Pure.input s → tail.map UInt256.toNat = payload →
      Link u p q coin other tail secondPC gap)
    (finish : ∀ u v k, Locked s u st → Preserved u v →
      Pure.Ready V1.code (Pure.input s) ⟨secondPC+17,payload,write 32 1 ++ q.tail⟩ v →
      gas v < k → done v (reference v k)) :
    Schedule s st cost extra firstPC p q coin other payload secondPC gap done out := by
  unfold Protected at h
  unfold Schedule
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  split <;> rename_i c <;> first | rwa [ite_eq_left c] at h | rw [ite_eq_right c] at h
  obtain ⟨t,locked,left,res⟩ := h
  have beginCall := res.more (path t locked)
  unfold Resume at beginCall
  split
  next low =>
    rwa [ite_eq_left (show gas t < 24+extra by omega)] at beginCall
  next enough =>
    rw [ite_eq_right (show ¬gas t < 24+extra by omega)] at beginCall
    obtain ⟨u,k,first,same,spent,lt,rfl⟩ := beginCall
    have live := locked.same same
    have pos : u.machineState.pc.toNat = firstPC := congrArg Frame.pc first.projected
    let tail := u.machineState.stack.drop 6
    have stack : tail.map UInt256.toNat = payload := by
      unfold tail
      rw [List.map_drop,(Frame.mk.inj first.projected).2.1]
      rfl
    have fit : p.amount < modulus := by
      rcases amount with a|a
      · exact a
      rw [←stack] at a
      obtain ⟨v,_,eq⟩ := List.mem_map.mp a
      rw [←eq]
      exact Word.fits v
    have assets : Pure.Installed u.accountMap coin rt ∧
        Pure.Installed u.accountMap other rt := by
      generalize p.collect = col at route
      cases route <;> first | exact ⟨live.mounted.first,live.mounted.second⟩
                            | exact ⟨live.mounted.second,live.mounted.first⟩
    have entry : Pure.Ready V1.code (Pure.input s) (start firstPC p coin tail) u := by
      rw [start,stack]; exact first
    have ready := mkReady entry route (live.env ▸ sender : u.executionEnv.source = p.sender)
      (live.mounted.self.trans pool.symm) live.mounted.self
      (by rw [←stack,List.length_map] at height; exact height) fit assets.1 assets.2
    have pair := ready.pair (by rw [first.args]; exact first.bound)
      (connect u tail pos first.args stack) k lt
    refine ⟨u,tail,live,by omega,pos,stack,ready,pair.finish ready ?_⟩
    intro v n kept final budget
    rw [first.args,stack] at final
    exact finish u v n live kept final budget

end FormalEVM.Bridge.ERC20.Pool
