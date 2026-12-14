import TokenResume
import TokenIntervals

/-! Consecutive token calls in the literal seed and both swap routes.
    The second precondition is a conclusion of successful execution of
    the first frame and the checked interval immediately after it. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet)
open Pure.Static (price)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

variable {s : State} {p q : Packet} {coin other sender : AccountAddress} {tail : List UInt256}
  {pc fee fuel : Nat}

theorem Link.seed (sender : AccountAddress) (dx : Nat) (pos : s.machineState.pc.toNat = 332) :
    Link s ⟨true,sender,256,dx,0⟩ ⟨true,sender,256,Token.arg (Pure.input s) 36,0⟩
      30 40 [] 372 36 := by
  refine ⟨.seedB,rfl,rfl,read_lt _ _,?_⟩
  rw [pos]
  simpa only [List.append_assoc,Packet.tail,Packet.memory,Packet.method,Packet.w2,Packet.w3,
    start,Token.arg,List.map_nil,↓reduceIte] using! otherSeed (Pure.input s) sender.val 256 dx

theorem Link.trade (sender : AccountAddress) (dx dy x y mode : Nat)
    (pos : s.machineState.pc.toNat = 631)
    (direction : (coin = 30 ∧ other = 40) ∨ (coin = 40 ∧ other = 30))
    (stack : tail.map UInt256.toNat = [dx,dy,x,y,coin.val,mode]) :
    Link s ⟨true,sender,256,dx,0⟩ ⟨false,sender,256,dy,dx⟩ coin other tail 671 39 := by
  have fit : dy < modulus := by
    have mem : dy ∈ tail.map UInt256.toNat := by rw [stack]; simp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact Word.fits v
  refine ⟨?_,rfl,rfl,fit,?_⟩
  · rcases direction with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor
  · have target : 54 ^^^ coin.val = other.val := by
      rcases direction with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [pos,start,stack]
    simpa only [target,List.append_assoc,Packet.tail,Packet.memory,Packet.method,
      Packet.w2,Packet.w3,Bool.false_eq_true,↓reduceIte] using!
      otherTrade (Pure.input s) sender.val 256 dx dy x y coin.val mode

instance (p : Packet) (coin : AccountAddress) (tail : List UInt256) (s : State) :
    Decidable (Pass p coin tail s) := by unfold Pass; dsimp only; infer_instance

def reject (t : State) (out : Result) : Prop :=
  if gas t < 46 then out = .error .OutOfGass
  else ∃ g : UInt256, out = .ok (.revert g .empty) ∧ g.toNat = gas t - 46

/-- The complete two-CALL interval. The last PC is 389 (seed) or 688
    (swap). A failed child never yields a pool success through this path. -/
def Pair (s : State) (p q : Packet) (coin other : AccountAddress)
    (tail : List UInt256) (pc fee : Nat) (out : Result) : Prop :=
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
    else ∃ u k, Pure.Ready V1.code (Pure.input s)
      ⟨pc+17,tail.map UInt256.toNat,write 32 1 ++ q.tail⟩ u ∧
      Pure.Untouched b u ∧ gas u = gas b - 41 ∧ gas u < k ∧ out = reference u k

theorem Ready.pair (h : Ready s p coin other tail) (small : (Pure.input s).data.length < modulus)
    (next : Link s p q coin other tail pc fee)
    (fuel : Nat) (budget : gas s < fuel) :
    Pair s p q coin other tail pc fee (reference s fuel) := by
  unfold Pair
  dsimp only
  by_cases low : gas s < 2 + price s coin
  · rw [ite_eq_left low]
    have e := h.validate small fuel budget
    rwa [ite_eq_left low] at e
  rw [ite_eq_right low]
  by_cases ok : Pass p coin tail s
  case neg =>
    rw [ite_eq_left ok]
    simpa only [low,false_or,reject] using! h.rejected small fuel budget ok
  rw [ite_eq_right (not_not.mpr ok)]
  have progress := h.secondCall small next ok fuel budget
  simp only [low,false_or] at progress
  split at progress
  next short => rw [ite_eq_left short]; exact progress
  next funded =>
    rw [ite_eq_right funded]
    obtain ⟨t,k,pos,ready,clean,cost,bound,exec⟩ := progress
    have env : t.executionEnv = s.executionEnv := clean.env
    have same : Pure.input t = Pure.input s := by unfold Pure.input; rw [env]
    have limit : (Pure.input t).data.length < modulus := by rw [same]; exact small
    refine ⟨t,ready,clean,cost,pos,?_⟩
    rw [exec]
    by_cases low : gas t < 2 + price t other
    · rw [ite_eq_left low]
      have e := ready.validate limit k bound
      rwa [ite_eq_left low] at e
    rw [ite_eq_right low]
    by_cases ok : Pass q other tail t
    · rw [ite_eq_right (not_not.mpr ok)]
      simpa only [low,false_or,pos,same,ready.acceptedMemory ok] using! ready.accepted limit k bound ok
    · rw [ite_eq_left ok]
      simpa only [low,false_or,reject] using! ready.rejected limit k bound ok

end FormalEVM.Bridge.ERC20.Pool
