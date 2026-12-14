import amm.Machine
import Stable

/- Arithmetic part of ONE iteration, on the strict Curve runtime.
   Both fragments end immediately after MSTORE of the next approximation.
   For this local observation .ok carries memory in the first field.
   No other exit is a successful arithmetic step. -/
namespace AMM.Newton
open Dispatch (flag M)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def blocks : Dispatch.Image :=
  blocksFrom "dispatch/curve.runtime.hex" "1912:272 6980:112 19169:4"
def image : Program := ⟨blocks,0,0,0⟩

def one (e : Frame) (go : Step) : Step
  | [], st, m, _, logs => .ok m st logs
  | b::bs, st, m, s, logs => step image e go (b::bs) st m s logs

def observe (e : Frame) : Nat → Step
  | 0 => fun _ _ _ _ _ => .unsupported
  | n+1 => one e (observe e n)

def slice (e : Frame) (pc : Nat) (m : Store) :=
  observe e 220 (Dispatch.fetch blocks pc) [255,if pc = 1912 then 800 else 1184] m (fun _ => 0) []

def times (x y : Nat) (k : Nat → Result) :=
  let p := mul x y
  reject (flag ((flag (p / x = y) ||| flag (x = 0)) = 0)) (k p)
def plus (x y : Nat) (k : Nat → Result) :=
  reject (flag (x > add x y)) (k (add x y))
def minus (x y : Nat) (k : Nat → Result) :=
  reject (flag (x < y)) (k (sub x y))
def divide (x y : Nat) (k : Nat → Result) :=
  reject (flag (y = 0)) (k (x/y))

def dStep (m : Store) :=
  let d := m 576
  times d d fun n => divide n (m 704) fun p =>
  times p d fun n => divide n (m 736) fun p =>
  times p d fun n => divide n (m 768) fun p =>
  times p 3 fun u => plus (m 640) u fun u => times u d fun u =>
  times (m 672) d fun v => times 4 p fun w => plus v w fun v =>
  divide u v fun next =>
  .ok (put (put (put m 832 p) 544 d) 576 next) [255,800] []

def yStep (m : Store) :=
  let y := m 1152
  times y y fun p => plus p (m 928) fun top =>
  times 2 y fun t => plus t (m 1088) fun t =>
  minus t (m 640) fun bottom => divide top bottom fun next =>
  .ok (put (put m 1120 y) 1152 next) [255,1184] []


private def D (n off : Nat) (e : Frame) (m : Store) (stack : List Nat := [255,800]) :=
  observe e n ((Dispatch.fetch blocks 1912).drop off) stack m (fun _ => 0) []
private def Y (n off : Nat) (e : Frame) (m : Store) (stack : List Nat := [255,1184]) :=
  observe e n ((Dispatch.fetch blocks 6980).drop off) stack m (fun _ => 0) []

variable (e : Frame) (m : Store)
private theorem d1 (fuel : Nat) (m : Store) : D (fuel+36) 0 e m =
    times (m 576) (m 576) fun n => divide n (m 704) fun p =>
    D (fuel+4) 44 e (put m 832 p) := by rfl
private theorem d2 (fuel : Nat) (m : Store) : D (fuel+35) 44 e m =
    times (m 832) (m 576) fun n => divide n (m 736) fun p =>
    D (fuel+4) 87 e (put m 832 p) := by rfl
private theorem d3 (fuel : Nat) (m : Store) : D (fuel+39) 87 e m =
    times (m 832) (m 576) fun n => divide n (m 768) fun p =>
    D (fuel+4) 138 e (put (put m 832 p) 544 (m 576)) := by rfl
private theorem d4 (fuel : Nat) (m : Store) : D (fuel+52) 138 e m =
    times (m 832) 3 fun u => plus (m 640) u fun u => times u (m 576) fun top =>
    D (fuel+4) 199 e m [top,255,800] := by rfl
private theorem d5 (fuel : Nat) (m : Store) (top : Nat) : D (fuel+60) 199 e m [top,255,800] =
    times (m 672) (m 576) fun v => times 4 (m 832) fun w => plus v w fun v =>
    divide top v fun next => .ok (put m 576 next) [255,800] [] := by rfl

private theorem y1 (fuel : Nat) (m : Store) : Y (fuel+39) 0 e m =
    times (m 1152) (m 1152) fun p => plus p (m 928) fun top =>
    Y (fuel+4) 49 e (put m 1120 (m 1152)) [top,255,1184] := by rfl
private theorem y2 (fuel : Nat) (m : Store) (top : Nat) : Y (fuel+50) 49 e m [top,255,1184] =
    times 2 (m 1152) fun t => plus t (m 1088) fun t =>
    minus t (m 640) fun bottom => divide top bottom fun next =>
    .ok (put m 1152 next) [255,1184] [] := by rfl

private theorem overwrite (i a b : Nat) : put (put m i a) i b = put m i b := by
  funext k
  by_cases h : k = i <;> simp [put,h]

theorem bytesD : slice e 1912 m = dStep m := by
  change D 220 0 e m = _
  simp only [d1 e 184,d2 e 153,d3 e 118,d4 e 70,d5 e 14,overwrite]
  rfl
theorem bytesY : slice e 6980 m = yStep m := by
  change Y 220 0 e m = _
  simp only [y1 e 181,y2 e 135]
  rfl
#print axioms bytesD
#print axioms bytesY
end AMM.Newton
