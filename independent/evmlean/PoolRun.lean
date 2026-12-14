import PoolSchedule
import PoolSettlement

/-! The actual seed and exchange routes from TSTORE through both external
    calls and the last instruction of V1. No assumptions on return status,
    depth, funding, or storage of the installed tokens are needed here. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256 AccountAddress)
open FormalEVM.EVM
open FormalEVM.V1 (Packet arg)
open FormalEVM.DSL.Examples.V1 (Direction)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {s u : State} {st : Storage.State} {out : Result}
  {cost x y dx dy : Nat} {d : Direction} {buy : Bool}

def collect (s : State) (amount : Nat) : Packet := ⟨true,s.executionEnv.source,256,amount,0⟩
def send (s : State) (dx dy : Nat) : Packet := ⟨false,s.executionEnv.source,256,dy,dx⟩

def seedRun (s : State) (st : Storage.State) (cost : Nat) (out : Result) : Prop :=
  Schedule s st cost 40 332 (collect s (arg (Pure.input s) 4)) (collect s (arg (Pure.input s) 36))
    30 40 [] 372 36 (seedSettlement (Pure.input s)) out

theorem seedCalls (h : Access s (Pure.input s) cost cost ⟨300,[0,1],[]⟩ st out)
    (mounted : Mounted s) : seedRun s st cost out := by
  have a := h.protect mounted (.inl rfl) (by simp)
  refine a.schedule ?_ .seedA rfl rfl (by simp) (.inl (read_lt _ _)) ?_ ?_
  · intro t live
    have self := live.mounted.self
    rw [self,live.env]
    simpa only [before,collect,List.append_assoc,Packet.memory,Packet.method,Packet.tail,
      Packet.w2,Packet.w3,↓reduceIte] using! bodySeed (Pure.input s) s.executionEnv.source.val 256
  · intro u tail pos input shape
    have empty : tail = [] := List.map_eq_nil_iff.mp shape
    subst tail
    have r := Link.seed s.executionEnv.source (arg (Pure.input s) 4) pos
    rw [input] at r
    exact r
  · intro u v k live keeps final budget
    refine seedFinish ?_ (keeps.owner live.installed) budget
      (keeps.locked live.active) (by rw [keeps.env,live.writable])
    have sender : v.executionEnv.source = s.executionEnv.source := by rw [keeps.env,live.env]
    have self : v.executionEnv.codeOwner = 256 := by rw [keeps.env,live.mounted.self]
    simp only [V1.Commit.seedStart,Slots.env,self,sender]
    simpa only [collect,Packet.tail,Packet.w2,Packet.w3,↓reduceIte,List.append_assoc] using! final

def inputCoin (d : Direction) : AccountAddress :=
  match d with
  | .aToB => 30
  | .bToA => 40

def outputCoin (d : Direction) : AccountAddress :=
  match d with
  | .aToB => 40
  | .bToA => 30

def tradeRun (s : State) (st : Storage.State) (cost : Nat)
    (d : Direction) (buy : Bool) (x y dx dy : Nat) (out : Result) : Prop :=
  Schedule s st cost 37 631 (collect s dx) (send s dx dy)
    (inputCoin d) (outputCoin d) [dx,dy,x,y,d.inAsset,buy.toNat]
    671 39 (tradeSettlement d buy x y dx dy) out

theorem tradeCalls (h : Access s (Pure.input s) cost cost
    (V1.Quote.ready dx dy x y d.inAsset buy.toNat) st out)
    (mounted : Mounted s) : tradeRun s st cost d buy x y dx dy out := by
  have a := h.protect mounted (.inr rfl) (by simp)
  have asset : (inputCoin d).val = d.inAsset := by cases d <;> rfl
  refine a.schedule ?_ (by cases d <;> constructor) rfl rfl (by simp)
    (.inr (.head _)) ?_ ?_
  · intro t live
    rw [live.mounted.self,live.env]
    simpa only [before,collect,List.append_assoc,Packet.memory,Packet.method,Packet.tail,
      Packet.w2,Packet.w3,asset,↓reduceIte] using!
      bodyTrade (Pure.input s) s.executionEnv.source.val 256 dx dy x y d.inAsset buy.toNat
  · intro u tail pos _ shape
    refine Link.trade s.executionEnv.source dx dy x y buy.toNat pos ?_ ?_
    · cases d <;> decide
    · rw [asset]; exact shape
  · intro u v k live keeps final budget
    refine tradeFinish (d:=d) (buy:=buy) (i:=Pure.input s) ?_ (keeps.owner live.installed)
      budget (keeps.locked live.active) (by rw [keeps.env,live.writable])
    have sender : v.executionEnv.source = s.executionEnv.source := by rw [keeps.env,live.env]
    simp only [V1.Commit.tradeStart,Slots.env,sender]
    simpa only [send,Packet.tail,Packet.w2,Packet.w3,↓reduceIte,
      Bool.false_eq_true,List.append_assoc] using! final

end FormalEVM.Bridge.ERC20.Pool
