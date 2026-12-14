import FormalEVM.Liquidity.CommitPaths
import FormalEVM.V1.Commit

namespace FormalEVM.Liquidity.Commit
open EVM
open V1 (seedTopic seedLog)
open V1.Commit (appendLog seedMem)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def provideTopic : Nat := keccak "Provided(address,uint256,uint256,uint256)".toUTF8.toList
def removeTopic : Nat := keccak "Removed(address,uint256,uint256,uint256)".toUTF8.toList

theorem seedBinding : read 32 (code.drop 900) = seedTopic := by decide +kernel
theorem provideBinding : read 32 (code.drop 1170) = provideTopic := by decide +kernel
theorem removeBinding : read 32 (code.drop 1412) = removeTopic := by decide +kernel
attribute [local irreducible] seedTopic provideTopic removeTopic

def provideLog (self caller t a b : Nat) : Storage.Log :=
  ⟨self,[provideTopic,caller],write 32 t ++ write 32 a ++ write 32 b⟩

def removeLog (self caller t a b : Nat) : Storage.Log :=
  ⟨self,[removeTopic,caller],write 32 t ++ write 32 a ++ write 32 b⟩

def removeMem (t a b : Nat) := write 32 t ++ write 32 a ++ write 32 b
def provideMem (t a b : Nat) := removeMem t a b ++ write 32 b

variable (i : Input) (e : Storage.Env) (s : Storage.State)

theorem logSeed (w : e.static = false) (a b : Nat) :
    Storage.Plain code i e ⟨898,[],seedMem 256 a b⟩ s (10 + 1637 + 4)
      ⟨938,[0,0],seedMem 256 a b⟩ (appendLog s (seedLog e.self e.caller a b)) := by
  let m := seedMem 256 a b
  have len : m.length = 128 := by simp [m,seedMem]
  have topics := seedTopics i e s m
  rw [seedBinding] at topics
  refine Storage.join (Storage.join topics (Storage.one (g := 1637) (b := ⟨936,[],m⟩)
    (t := appendLog s (seedLog e.self e.caller a b)) ?_ (by simp))) (seedUnlock i e _ m)
  change Storage.extra 0xa2 e ⟨935,[0,64,seedTopic,e.caller],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

theorem logProvide (w : e.static = false) (t a b : Nat) :
    Storage.Plain code i e ⟨1168,[],provideMem t a b⟩ s (10 + 1893 + 4)
      ⟨1208,[0,0],provideMem t a b⟩ (appendLog s (provideLog e.self e.caller t a b)) := by
  let m := provideMem t a b
  have len : m.length = 128 := by simp [m,provideMem,removeMem]
  have topics := provideTopics i e s m
  rw [provideBinding] at topics
  refine Storage.join (Storage.join topics (Storage.one (g := 1893) (b := ⟨1206,[],m⟩)
    (t := appendLog s (provideLog e.self e.caller t a b)) ?_ (by simp))) (provideUnlock i e _ m)
  change Storage.extra 0xa2 e ⟨1205,[0,96,provideTopic,e.caller],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

theorem logRemove (w : e.static = false) (t a b : Nat) :
    Storage.Plain code i e ⟨1410,[],removeMem t a b⟩ s (10 + 1893 + 4)
      ⟨1450,[0,0],removeMem t a b⟩ (appendLog s (removeLog e.self e.caller t a b)) := by
  let m := removeMem t a b
  have len : m.length = 96 := by simp [m,removeMem]
  have topics := removeTopics i e s m
  rw [removeBinding] at topics
  refine Storage.join (Storage.join topics (Storage.one (g := 1893) (b := ⟨1448,[],m⟩)
    (t := appendLog s (removeLog e.self e.caller t a b)) ?_ (by simp))) (removeUnlock i e _ m)
  change Storage.extra 0xa2 e ⟨1447,[0,96,removeTopic,e.caller],m⟩ s = _
  simp only [Storage.extra,w,expand,Storage.extend,len]
  rfl

end FormalEVM.Liquidity.Commit
