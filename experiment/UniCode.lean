import Fragment
import UniProofs

namespace Fragment.Prices
open Uni
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def mulCode := blockAt uni 0x571 0x585
def inStart := blockAt uni 0x585 0x5ce
def inEnd := blockAt uni 0x5ce 0x5d2
def outStart := blockAt uni 0x5d2 0x601
def outEnd := blockAt uni 0x601 0x626

variable (k b : Store) (mem0 mem32 ret : Nat) (r : List Nat)
def sectionRun (k b : Store) (mem0 mem32 : Nat) (code s : List Nat) :=
  block k code s b mem0 mem32

theorem multiply (x y : Nat) (hx : 0 < x) (fit : x*y < M) :
    sectionRun k b mem0 mem32 mulCode (x::y::ret::r) =
    .edge ret (x*y::r) b mem0 mem32 := by
  have q : (x*y)/x = y := Nat.mul_div_cancel_left _ hx
  change (if (flag (flag ((x*y)%M/x = y) = 0) &&& flag (flag (x = 0) = 0)) = 0
         then Exit.edge ret ((x*y)%M::r) b mem0 mem32 else _) = _
  simp [flag, Nat.mod_eq_of_lt fit, q, hx.ne']

theorem input_first (a x y : Nat) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (fit : x*1000+a*997 < M) :
    sectionRun k b mem0 mem32 inStart (a::x::y::ret::r) =
    .edge 0x571 (a*997::y::0x5ce::(x*1000+a*997)::ret::r) b mem0 mem32 := by
  have p : (a*997)/a = 997 := Nat.mul_div_cancel_left _ ha
  have q : (x*1000)/x = 1000 := Nat.mul_div_cancel_left _ hx
  have f : a*997 < M := by omega
  have g : x*1000 < M := by omega
  let n := a*997%M
  let u := x*1000%M
  change (if flag (x = 0) = 0 then
      (if flag (y = 0) = 0 then
        (if (flag (flag (a = 0) = 0) &&& flag (flag (n/a = 997) = 0)) = 0 then
          (if (1 &&& flag (flag (u/x = 1000) = 0)) = 0 then
            (if flag ((u+n)%M < u) = 0 then
              Exit.edge 0x571 (n::y::0x5ce::((u+n)%M)::ret::r) b mem0 mem32
              else _) else _) else _) else _) else _) = _
  simp [n, u, flag, hx.ne', hy.ne', ha.ne',
    Nat.mod_eq_of_lt f, Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt fit, p, q]

theorem input_last (p d : Nat) :
    sectionRun k b mem0 mem32 inEnd (p::d::ret::r) =
    .edge ret (p/d::r) b mem0 mem32 := rfl

theorem output_first (a x y : Nat) (hx : 0 < x) (hy : a < y) (word : y < M)
    (fit : (y-a)*997 < M) :
    sectionRun k b mem0 mem32 outStart (a::x::y::ret::r) =
    .edge 0x571 (x::a::0x601::((y-a)*997)::ret::r) b mem0 mem32 := by
  have p : ((y-a)*997)/(y-a) = 997 := Nat.mul_div_cancel_left _ (by omega)
  have sub : (y+M-a)%M = y-a := by
    rw [show y+M-a = M+(y-a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let z := (y+M-a)%M
  let v := z*997%M
  change (if flag (x = 0) = 0 then
      (if flag (flag (y > a) = 0) = 0 then
        (if (flag (flag (y = a) = 0) &&& flag (flag (v/z = 997) = 0)) = 0 then
          Exit.edge 0x571 (x::a::0x601::v::ret::r) b mem0 mem32 else _) else _) else _) = _
  simp only [v, z, sub]
  simp [flag, hx.ne', hy, Nat.mod_eq_of_lt fit, p, hy.ne']

theorem output_last (p d : Nat) (hp : 0 < p) (fit : p*1000 < M) (last : p*1000/d + 1 < M) :
    sectionRun k b mem0 mem32 outEnd (p::d::ret::r) =
    .edge ret ((p*1000/d+1)::r) b mem0 mem32 := by
  have q : (p*1000)/p = 1000 := Nat.mul_div_cancel_left _ hp
  let v := p*1000%M
  change (if (flag (flag (p = 0) = 0) &&& flag (flag (v/p = 1000) = 0)) = 0 then
        (if flag ((v/d+1)%M < v/d) = 0 then
          Exit.edge ret (((v/d+1)%M)::r) b mem0 mem32 else _) else _) = _
  simp [v, flag, hp.ne', Nat.mod_eq_of_lt fit, q, Nat.mod_eq_of_lt last]

-- Follow only the two certified internal links. An unexpected PC is a failure.
def resume (k : Store) (pc : Nat) (code : List Nat) (e : Exit) : Exit :=
  match e with
  | .edge j s σ p q => if pc = j then sectionRun k σ p q code s else .invalid
  | _ => .invalid

def inputPrice (k b : Store) (mem0 mem32 : Nat) (s : List Nat) :=
  sectionRun k b mem0 mem32 inStart s |> resume k 0x571 mulCode |> resume k 0x5ce inEnd
def outputPrice (k b : Store) (mem0 mem32 : Nat) (s : List Nat) :=
  sectionRun k b mem0 mem32 outStart s |> resume k 0x571 mulCode |> resume k 0x601 outEnd

theorem input_refines (a x y shares : Nat) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (fit : x*1000+a*997 < M) (prod : a*997*y < M) :
    ∃ q, inputPrice k b mem0 mem32 (a::x::y::ret::r) = .edge ret (q::r) b mem0 mem32 ∧
      swapIn x y a q shares shares ∧ product x y a q := by
  have good := in_correct x y a shares hx
  refine ⟨exactIn a x y, ?_, good, in_product hx good⟩
  unfold inputPrice
  rw [input_first k b mem0 mem32 ret r a x y ha hx hy fit]
  simp only [resume, ↓reduceIte]
  rw [multiply _ _ _ _ _ _ _ _ (by omega) prod]
  simp only [↓reduceIte]
  exact input_last ..

theorem output_refines (a x y shares : Nat) (ha : 0 < a) (hx : 0 < x) (hy : a < y)
    (word : y < M) (fit : (y-a)*997 < M) (prod : x*a*1000 < M)
    (last : x*a*1000/((y-a)*997)+1 < M) :
    ∃ q, outputPrice k b mem0 mem32 (a::x::y::ret::r) = .edge ret (q::r) b mem0 mem32 ∧
      swapOut x y q a shares shares ∧ product x y q a := by
  have good := out_correct x y a shares hy
  refine ⟨exactOut a x y, ?_, good, out_product good⟩
  unfold outputPrice
  rw [output_first k b mem0 mem32 ret r a x y hx hy word fit]
  simp only [resume, ↓reduceIte]
  rw [multiply _ _ _ _ _ _ x a hx (by omega)]
  simp only [↓reduceIte]
  exact output_last _ _ _ _ _ _ _ _ (Nat.mul_pos hx ha) prod last

#print axioms input_refines
#print axioms output_refines
end Fragment.Prices
