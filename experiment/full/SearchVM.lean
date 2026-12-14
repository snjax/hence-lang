import full.Reachable
namespace Proof.Search.VM
open AMM
open Dispatch (M flag)
open Guard (cmp term)
set_option maxRecDepth 80000
set_option maxHeartbeats 14000000

-- Read all suffixes reached by jumps. The other entries are straight-line
-- code, including the two full-word RETURN arguments.
def image : Program := ⟨blocksFrom "full/search.runtime.hex"
  "0:366 86:280 187:179 191:175 232:134 332:34 336:30 362:4",0,0,0⟩
def code := Dispatch.fetch image.blocks
def run (e : Frame) : Nat → Step
  | 0 => fun _ _ _ _ _ => .unsupported
  | n+1 => fun bytes st m s l => match bytes,st with
    | 9::tail,x::y::z::t => run e n tail ((if z = 0 then 0 else x*y%z)::t) m s l
    | 25::tail,x::t => run e n tail ((M-1-x)::t) m s l
    | 54::tail,t => run e n tail (e.d.size::t) m s l
    | 243::_,32::64::_ => .ok s [m 32,m 64] l
    | _,_ => step image e (run e n) bytes st m s l

def start (p : Bool) := code (if p then 232 else 86)
def done (p : Bool) := (start p).drop (if p then 117 else 118)
def middle (l h : Nat) := add h l >>> 1
def test (p : Bool) (a x t z u : Nat) :=
  let d := if p then t else u
  let y := if p then u else t
  cmp true (term a x y z d) (mul d d * mul d d)

variable (e : Frame) (m s : Store) (p : Bool) (n a x t z l h : Nat)
def head (e : Frame) (m s : Store) (p : Bool) (n a x t z l h : Nat) :=
  run e n (start p) [l,h,a,x,t,z] m s []
def splitAt (e : Frame) (m s : Store) (p : Bool) (n a x t z l h c u : Nat) :=
  run e n ((start p).drop 90) [c,u,l,h,a,x,t,z] m s []

theorem compute :
    head e m s p (n+88) a x t z l h =
      splitAt e m s p n a x t z l h (test p a x t z (middle l h)) (middle l h) := by
  cases p <;> rfl

def next (e : Frame) (m s : Store) (p : Bool) (n a x t z l h : Nat) :=
  let i := sub (m 0) 1
  branch i (head e (put m 0 i) s p n a x t z l h)
    (run e n (done p) [l,h,a,x,t,z] (put m 0 i) s [])

def overhead (p : Bool) := if p then 16 else 17
theorem choose (c u : Nat) :
    splitAt e m s p (n+overhead p) a x t z l h c u =
    branch (if p then c else flag (c = 0))
      (next e m s p n a x t z u h) (next e m s p n a x t z l u) := by
  cases p <;> rfl

theorem bridge (d h' a' x' t' z' : Nat) :
    run e (n+21) (done false) [d,h',a',x',t',z'] m s [] =
      head e (put (put m 32 d) 0 108) s true n (e.d.load 0) (e.d.load 128) d
        (e.d.load 96) 0 (e.d.load 64) := by rfl

theorem returned :
    run e 10 (done true) [l,h,a,x,t,z] m s [] = .ok s [m 32,l] [] := by rfl
end Proof.Search.VM
