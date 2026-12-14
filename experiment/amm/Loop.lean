import amm.Arithmetic
namespace AMM.Newton
open Dispatch (flag M)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
-- Observe the stack at the exit (after two POPs) or re-entry (after JUMPDEST).
def tails : Dispatch.Image := blocksFrom "dispatch/curve.runtime.hex" "1912:373 6980:213"
def jumps : Dispatch.Image := blocksFrom "dispatch/curve.runtime.hex"
  "1912:1 2228:5 2233:52 2264:21 2265:20 2282:3 6980:1 7136:5 7141:52 7172:21 7173:20 7190:3 19169:4"
def observeTail (e : Frame) : Nat → Step
  | 0 => fun _ _ _ _ _ => .unsupported
  | n+1 => fun bytes st m s logs => match bytes with
    | [] => .ok m st logs
    | b::bs => step ⟨jumps,0,0,0⟩ e (observeTail e n) (b::bs) st m s logs

structure Layout where
  start : Nat
  offset : Nat
  prev : Nat
  current : Nat
  counter : Nat

def layoutD : Layout := ⟨1912,272,544,576,800⟩
def layoutY : Layout := ⟨6980,112,1120,1152,1184⟩

def tail (l : Layout) (e : Frame) (m : Store) :=
  observeTail e 60 ((Dispatch.fetch tails l.start).drop l.offset) [255,l.counter] m (fun _ => 0) []

def advance (l : Layout) (m : Store) :=
  let n := add 1 (m l.counter)
  let t := put m l.counter n
  branch (flag (flag (255 = n) = 0)) (.ok t [255,l.counter] []) (.ok t [] [])

def difference (l : Layout) (m : Store) (x y : Nat) :=
  minus x y fun v => branch (flag (flag (flag (v > 1) = 0) = 0)) (advance l m) (.ok m [] [])

def controls (l : Layout) (m : Store) :=
  let a := m l.prev
  let b := m l.current
  branch (flag (flag (b > a) = 0)) (difference l m a b) (difference l m b a)

theorem controlD (e : Frame) (m : Store) : tail layoutD e m = controls layoutD m := by rfl
theorem controlY (e : Frame) (m : Store) : tail layoutY e m = controls layoutY m := by rfl

theorem differenceSpec (l : Layout) (m : Store) (x y : Nat) (hy : y ≤ x) (hx : x < M) :
    difference l m x y = if x ≤ y+1 then .ok m [] [] else advance l m := by
  rw [difference,checkedMinus _ _ _ hx,ite_eq_right (Nat.not_lt.mpr hy)]
  by_cases le : x ≤ y+1
  · have : ¬ x-y > 1 := by omega
    simp [branch,flag,this,le]
  · have : x-y > 1 := by omega
    simp [branch,flag,this,le]

theorem controlSpec (l : Layout) (m : Store) (hp : m l.prev < M) (hc : m l.current < M)
    (hi : m l.counter < 255) :
    controls l m =
      if m l.current ≤ m l.prev + 1 ∧ m l.prev ≤ m l.current + 1 then .ok m [] [] else
      let i := m l.counter + 1
      .ok (put m l.counter i) (if i = 255 then [] else [255,l.counter]) [] := by
  have inc : advance l m =
      .ok (put m l.counter (m l.counter+1))
        (if m l.counter+1 = 255 then [] else [255,l.counter]) [] := by
    have fit : 1 + m l.counter < M := Nat.lt_of_le_of_lt (by omega : 1 + m l.counter ≤ 255) (by decide)
    simp only [advance,add,Nat.mod_eq_of_lt fit]
    simp only [Nat.add_comm 1]
    by_cases eq : 255 = m l.counter + 1
    · simp [flag,branch,← eq]
    · simp [flag,branch,eq,Ne.symm eq]
  by_cases gt : m l.current > m l.prev
  · simp [controls,branch,flag,gt,differenceSpec l m _ _ (Nat.le_of_lt gt) hc,inc,
      show m l.prev ≤ m l.current + 1 by omega]
  · simp [controls,branch,flag,gt,differenceSpec l m _ _ (Nat.le_of_not_gt gt) hp,inc,
      show m l.current ≤ m l.prev+1 by omega]
#print axioms controlD
#print axioms controlY
#print axioms controlSpec
end AMM.Newton
