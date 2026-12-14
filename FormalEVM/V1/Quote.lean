import FormalEVM.V1.QuotePaths
import FormalEVM.V1.QuoteMath
import FormalEVM.DSL.Examples.V1Execution
import FormalEVM.World.ExecutionOps

namespace FormalEVM.V1.Quote
open EVM DSL.Examples.V1

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

def reserves (d : Direction) (x y : Nat) : Nat :=
  match d with
  | .aToB => packedReserves x y
  | .bToA => packedReserves y x

def loadCost (s : Storage.State) (d : Direction) :=
  3 + Storage.sloadCost (s.warm 0) + 46 + (if 30 = d.inAsset then 0 else 3) + 9

def beforeAddress (caller x y asset mode : Nat) : Frame :=
  ⟨483,[caller,flag (x = 0),x,y,asset,mode],[]⟩

def afterAddress (pool caller x y asset mode : Nat) : Frame :=
  ⟨484,[pool,caller,flag (x = 0),x,y,asset,mode],[]⟩

variable {x y : Nat}

theorem load (i : Input) (e : Storage.Env) (s : Storage.State) (d : Direction) (mode : Nat)
    (slot : s.current 0 = reserves d x y) (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    Storage.Plain code i e ⟨456,[d.inAsset,mode],[]⟩ s (loadCost s d)
      (beforeAddress e.caller x y d.inAsset mode) (s.touch 0) := by
  have first := Storage.join (key i e s d.inAsset mode) (Storage.loadStep rfl (by simp))
  rw [slot] at first
  have half := Storage.join first (unpack i e (s.touch 0) _ d.inAsset mode)
  cases d
  · have fits : x < 2^128 := by omega
    rw [show reserves .aToB x y = packedReserves x y by rfl,
      ite_eq_left (show 128 < 256 by decide),unpackLow y fits,unpackHigh y fits] at half
    exact Storage.join half (sender i e (s.touch 0) x y 30 mode)
  · have fits : y < 2^128 := by omega
    rw [show reserves .bToA x y = packedReserves y x by rfl,
      ite_eq_left (show 128 < 256 by decide),unpackLow x fits,unpackHigh x fits] at half
    exact Storage.join (Storage.join half (reverse i e (s.touch 0) y x 40 mode))
      (sender i e (s.touch 0) x y 40 mode)

def extra (dx : Nat) := if dx >>> 161 = 0 then 0 else 23

theorem priceArgument (i : Input) (e : Storage.Env) (s : Storage.State)
    (x y asset mode : Nat) :
    let dx := read 32 (i.data.drop 4)
    Storage.Plain code i e ⟨501,[x,y,asset,mode],[]⟩ s (28 + extra dx)
      ⟨512,[clipped dx,x,y,asset,mode],[]⟩ s := by
  have h := threshold i e s x y asset mode
  dsimp only [clipped,extra]
  by_cases lo : read 32 (i.data.drop 4) >>> 161 = 0
  · simp only [ite_eq_left lo] at h ⊢
    exact h
  · simp only [ite_eq_right lo] at h ⊢
    exact Storage.join h (clamp i e s _ x y asset mode)

def ready (dx dy x y asset mode : Nat) : Frame :=
  ⟨600,[0,1,dx,dy,x,y,asset,mode],[]⟩

def stopped (stack : List Nat) : Frame := ⟨58,stack,[]⟩

def inputPlan (x y asset mode dx limit : Nat) : Nat × Frame :=
  if limit = 0 then (22,stopped [x,y,asset,mode])
  else
    let dy := exactIn x y dx
    let gas := 22 + (28 + extra dx) + 72
    if dy < limit then (gas,stopped [dy,x,y,asset,mode])
    else (gas + 17 + 6,ready dx dy x y asset mode)

theorem inputPath (i : Input) (e : Storage.Env) (s : Storage.State) (asset mode : Nat)
    (hx : 0 < x) (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    let result := inputPlan x y asset mode (read 32 (i.data.drop 4)) (read 32 (i.data.drop 36))
    Storage.Plain code i e ⟨494,[x,y,asset,mode],[]⟩ s result.1 result.2 s := by
  have m := minimum i e s x y asset mode
  dsimp only [inputPlan]
  by_cases zero : read 32 (i.data.drop 36) = 0
  · simp only [ite_eq_left zero] at m ⊢
    exact m
  simp only [ite_eq_right zero] at m ⊢
  have start := Storage.join m (priceArgument i e s x y asset mode)
  have priced := priceIn i e s (clipped (read 32 (i.data.drop 4))) x y asset mode
  rw [input_word bx by' (clipped_le (read 32 (i.data.drop 4))),clipped_price hx bx by'] at priced
  have h := Storage.join start priced
  by_cases low : exactIn x y (read 32 (i.data.drop 4)) < read 32 (i.data.drop 36)
  · simp only [ite_eq_left low] at h ⊢
    exact h
  · simp only [ite_eq_right low] at h ⊢
    exact Storage.join (Storage.join h (original i e s _ x y asset mode))
      (prepare i e s _ _ x y asset mode)

def outputPlan (x y asset mode dy limit : Nat) : Nat × Frame :=
  if dy < y ∧ dy ≠ 0 then
    let dx := exactOut x y dy
    if dx > limit then (41 + 72,stopped [dx,dy,x,y,asset,mode])
    else (41 + 72 + 6,ready dx dy x y asset mode)
  else (41,stopped [dy,x,y,asset,mode])

private theorem flag_zero (p : Prop) [Decidable p] : flag p = 0 ↔ ¬p := by
  by_cases h : p <;> simp [flag,h]

theorem outputPath (i : Input) (e : Storage.Env) (s : Storage.State) (asset mode : Nat)
    (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    let result := outputPlan x y asset mode (read 32 (i.data.drop 4)) (read 32 (i.data.drop 36))
    Storage.Plain code i e ⟨556,[x,y,asset,mode],[]⟩ s result.1 result.2 s := by
  have h := buy i e s x y asset mode
  simp only [Nat.or_eq_zero_iff,flag_zero,Decidable.not_not] at h
  dsimp only [outputPlan]
  by_cases valid : read 32 (i.data.drop 4) < y ∧ read 32 (i.data.drop 4) ≠ 0
  · simp only [ite_eq_left valid] at h ⊢
    have price := priceOut i e s (read 32 (i.data.drop 4)) x y asset mode
    rw [output_word bx by' valid.1] at price
    have done := Storage.join h price
    by_cases high : exactOut x y (read 32 (i.data.drop 4)) > read 32 (i.data.drop 36)
    · simp only [ite_eq_left high] at done ⊢
      exact done
    · simp only [ite_eq_right high] at done ⊢
      exact Storage.join done (prepare i e s _ _ x y asset mode)
  · simp only [ite_eq_right valid] at h ⊢
    exact h

def plan (pool caller x y asset mode amount limit : Nat) : Nat × Frame :=
  if pool ≠ caller ∧ x ≠ 0 then
    let chosen := if mode = 0 then inputPlan x y asset mode amount limit
                  else outputPlan x y asset mode amount limit
    (19 + 16 + chosen.1,chosen.2)
  else (19,stopped [x,y,asset,mode])

theorem checked (i : Input) (e : Storage.Env) (s : Storage.State) (pool asset mode : Nat)
    (bx : x ≤ 10^24) (by' : y ≤ 10^24) :
    let result := plan pool e.caller x y asset mode (read 32 (i.data.drop 4)) (read 32 (i.data.drop 36))
    Storage.Plain code i e (afterAddress pool e.caller x y asset mode) s result.1 result.2 s := by
  have h := guardPool i e s pool e.caller (flag (x = 0)) x y asset mode
  simp only [Nat.or_eq_zero_iff,flag_zero] at h
  dsimp only [plan]
  by_cases valid : pool ≠ e.caller ∧ x ≠ 0
  · simp only [ite_eq_left valid] at h ⊢
    have hop := Storage.join h (select i e s x y asset mode)
    by_cases input : mode = 0
    · simp only [ite_eq_left input] at hop ⊢
      exact Storage.join hop (inputPath i e s asset mode (Nat.pos_of_ne_zero valid.2) bx by')
    · simp only [ite_eq_right input] at hop ⊢
      exact Storage.join hop (outputPath i e s asset mode bx by')
  · simp only [ite_eq_right valid] at h ⊢
    exact h
end FormalEVM.V1.Quote
