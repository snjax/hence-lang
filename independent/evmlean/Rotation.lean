import Lanes

open private FormalEVM.EVM.Keccak.lane
  FormalEVM.EVM.Keccak.rotate
  FormalEVM.EVM.Keccak.rhoPi
  from FormalEVM.EVM.Keccak
open private Ethereum.Crypto.Keccak256.rotl
  from Ethereum.Crypto.Keccak256

namespace FormalEVM.Bridge.Keccak
open Ethereum.Crypto.Keccak256 (Lanes)
open FormalEVM.EVM

/-- (destination, source, rotation) for the orbit starting at (1,0).
    The proof below reduces the original coordinate recurrence to this table. -/
private def orbit : List (Nat × Nat × Nat) :=
  [(10,1,1), (7,10,3), (11,7,6), (17,11,10), (18,17,15), (3,18,21),
   (5,3,28), (16,5,36), (8,16,45), (21,8,55), (24,21,2), (4,24,14),
   (15,4,27), (23,15,41), (19,23,56), (13,19,8), (12,13,25), (2,12,43),
   (20,2,62), (14,20,18), (22,14,39), (9,22,61), (6,9,20), (1,6,44)]

private abbrev Triple := Nat × Nat × Nat

private def item (s : Nat) (t : Triple) :=
  FormalEVM.EVM.Keccak.rotate (FormalEVM.EVM.Keccak.lane s (t.2.1%5) (t.2.1/5)) t.2.2

private def insertLane (s a : Nat) (t : Triple) :=
  a ||| (item s t <<< (64*t.1))

set_option maxHeartbeats 2000000 in
private theorem walk (s : Nat) :
    FormalEVM.EVM.Keccak.rhoPi s = orbit.foldl (insertLane s) (FormalEVM.EVM.Keccak.lane s 0 0) := by
  rfl

private def pick (s j a : Nat) : List Triple → Nat
  | [] => a
  | t::ts => if j=t.1 then item s t else pick s j a ts

private theorem absent (s j a : Nat) (l : List Triple) (h : j ∉ l.map Prod.fst) :
    pick s j a l = a := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [pick,ite_eq_right h.1,ih h.2]

private theorem extract (s j a : Nat) (l : List Triple)
    (unique : (l.map Prod.fst).Nodup)
    (clean : j ∈ l.map Prod.fst → cut a j = 0) :
    cut (l.foldl (insertLane s) a) j = pick s j (cut a j) l := by
  induction l generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [List.map_cons,List.mem_cons] at clean
    have lim : item s t < 2^64 := by
      unfold item; rw [rotate,lane]; exact bound (limit _ _) _
    have equation : cut (insertLane s a t) j =
        cut a j ||| (if j=t.1 then item s t else 0) := by
      unfold insertLane; rw [join,single lim]
    rw [List.foldl_cons,ih _ unique.2,equation,pick]
    · by_cases eq : j=t.1
      · rw [ite_eq_left eq,ite_eq_left eq,clean (.inl eq),Nat.zero_or,absent]
        rw [eq]; exact unique.1
      · rw [ite_eq_right eq,ite_eq_right eq,Nat.or_zero]
    · intro mem
      have ne : j ≠ t.1 := by rintro rfl; exact unique.1 mem
      rw [equation,ite_eq_right ne,clean (.inr mem),Nat.or_zero]

def rho (s j : Nat) :=
  pick s j (if j=0 then cut s 0 else 0) orbit

theorem rhoPi (s j : Nat) : cut (FormalEVM.EVM.Keccak.rhoPi s) j = rho s j := by
  rw [walk,lane,show 5*0+0=0 from rfl,extract _ _ _ _ (by decide),small (limit _ _)]
  · rfl
  · intro mem
    have nz : j ≠ 0 := by rintro rfl; exact (by decide : 0 ∉ orbit.map Prod.fst) mem
    rw [small (limit _ _),ite_eq_right nz]

private def sample (f : Nat → Nat) (j a : Nat) : List Triple → Nat
  | [] => a
  | t::ts =>
    if j=t.1 then Ethereum.Crypto.Keccak256.rotl (f t.2.1) t.2.2
    else sample f j a ts

def turned (f : Nat → Nat) (j : Nat) :=
  sample f j (if j=0 then f 0 else 0) orbit

theorem turns (s j : Nat) (f : Nat → Nat) (eq : ∀ i, i < 25 → cut s i = f i) :
    cut (FormalEVM.EVM.Keccak.rhoPi s) j = turned f j := by
  have aux (a : Nat) (l : List Triple) (h : ∀ t ∈ l, t.2.1 < 25) :
      pick s j a l = sample f j a l := by
    induction l with
    | nil => rfl
    | cons t ts ih =>
      rw [pick,sample]
      split
      · unfold item
        rw [lane,show 5*(t.2.1/5)+t.2.1%5=t.2.1 by omega,eq _ (h t (.head _)),rotate]
      · exact ih (fun x hx => h x (.tail _ hx))
  rw [rhoPi,rho,turned,eq 0 (by decide)]
  apply aux
  decide

end FormalEVM.Bridge.Keccak
