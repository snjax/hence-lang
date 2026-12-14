import full.Bounds
namespace Proof.Guard
open AMM Proof.Curve
open Dispatch (M flag)
set_option maxHeartbeats 7000000
set_option maxRecDepth 60000

inductive Exit
  | ok (stack : List Nat)
  | revert
  | invalid

-- A test is followed by PUSH2 19169, JUMPI. The linked failure block
-- is a JUMPDEST, PUSH0, PUSH0, REVERT. No changes to memory or storage.
def branch (m : Store) (c : Code) (s : List Nat) (k : List Nat → Exit) :=
  match eval m c s with
  | some (v::t) => if v = 0 then k t else Exit.revert
  | _ => Exit.invalid

def fail : Code := [97,74,225,87]
def tests : List Code := [[128,96,24,28],[129,96,108,28],[130,96,108,28],
    [131,96,108,28],[132,96,108,28],[133,96,108,28],[134,96,108,28],[129,21]]
def fourth : Code := [129,128,2,128] ++ wide
def comparisons := [endpoint false false,endpoint false true,endpoint true false,endpoint true true]
def cleanup : Code := [80,80,80,80,80,80,80,80,80]
def bytes := prelude ++ tests.flatMap (· ++ fail) ++ fourth ++
  comparisons.flatMap (· ++ fail) ++ cleanup

def series (m : Store) (cs : List Code) (k : List Nat → Exit) : List Nat → Exit :=
  cs.foldr (fun c next s => branch m c s next) k

def endBlock (m : Store) (s : List Nat) :=
  match eval m cleanup s with
  | some t => Exit.ok t
  | none => .invalid

def prices (m : Store) (s : List Nat) :=
  match eval m fourth s with
  | some t => series m comparisons (endBlock m) t
  | none => .invalid

def run (m : Store) (s : List Nat) :=
  match eval m prelude s with
  | some t => series m tests (prices m) t
  | none => .invalid

def bounded (u : Input) :=
  decide (u.a < amp ∧ u.d < cap ∧ u.v < cap ∧ u.w < cap ∧
          u.z < cap ∧ u.y < cap ∧ u.x < cap ∧ 0 < u.d)

theorem range (m : Store) (u : Input) (s : List Nat) (k : List Nat → Exit) :
    series m tests k (u.stack s) =
      if bounded u then k (u.stack s) else .revert := by
  change (if u.a / 2^24 = 0 then
    if u.d / 2^108 = 0 then
      if u.v / 2^108 = 0 then
        if u.w / 2^108 = 0 then
          if u.z / 2^108 = 0 then
            if u.y / 2^108 = 0 then
              if u.x / 2^108 = 0 then
                if flag (u.d = 0) = 0 then k (u.stack s) else Exit.revert
              else .revert
            else .revert
          else .revert
        else .revert
      else .revert
    else .revert
  else .revert) = _
  have zz : flag (u.d = 0) = 0 ↔ 0 < u.d := by simp [flag,Nat.pos_iff_ne_zero]
  simp only [bounded,decide_eq_true_eq,cap,amp,zz]
  split_ifs <;> first | rfl | omega

theorem fourthCode (m : Store) (u : Input) (s : List Nat) (hd : u.d < cap) :
    eval m fourth (u.stack s) = some (u.d^4%M::Wide.high (u.d^4)::u.stack s) := by
  have eq : mul u.d u.d * mul u.d u.d = u.d^4 := by
    have le := Nat.mul_le_mul hd.le hd.le
    unfold mul
    rw [Nat.mod_eq_of_lt (le.trans_lt (by decide : cap*cap < M))]
    ring
  rw [← eq]
  rfl

theorem oneTest (m : Store) (u : Input) (s : List Nat) (post upper : Bool)
    (b : bounded u) (k : List Nat → Exit) :
    let x := if post then u.w else u.x
    let y := if post then u.v else u.y
    let v := if upper then y+radius y else y-radius y
    let p := product u.a x v u.z u.d
    let t := u.d^4%M::Wide.high (u.d^4)::u.stack s
    branch m (endpoint post upper) t k =
      if (if upper then u.d^4 ≤ p else p ≤ u.d^4) then k t else .revert := by
  obtain ⟨ha,hd,hv,hw,hz,hy,hx,_⟩ := of_decide_eq_true b
  have bd := (Nat.pow_le_pow_left hd.le 4).trans_lt (by decide : cap^4 < (M-1)^2)
  obtain ⟨eq,hp⟩ := ends u.a (if post then u.w else u.x) (if post then u.v else u.y)
    u.z u.d upper ha (by split <;> assumption) (by split <;> assumption) hz hd
  dsimp only
  unfold branch
  rw [pointCode]
  simp only [Input.amount,eq,cmpExact _ _ _ hp bd]

def valid (u : Input) := bounded u && check u.a u.x u.y u.z u.d && check u.a u.w u.v u.z u.d

theorem allWords (m : Store) (s : List Nat) :
    run m s = if valid (read m) then Exit.ok s else .revert := by
  unfold run
  rw [enter]
  let u := read m
  change series m tests (prices m) (u.stack s) = if valid u then Exit.ok s else .revert
  rw [range]
  by_cases h : bounded u = true
  · rw [ite_eq_left h]
    have hd := (of_decide_eq_true h).2.1
    unfold prices
    rw [fourthCode _ _ _ hd]
    simp only [series,comparisons,List.foldr_cons,List.foldr_nil,oneTest _ _ _ _ _ h,
      Bool.false_eq_true,↓reduceIte,valid,h,Bool.true_and,Proof.Curve.check,Bool.and_eq_true,decide_eq_true_eq]
    split_ifs <;> first | rfl | tauto
  · simp [valid,h]

theorem verified (m : Store) (s : List Nat) :
    let u := read m
    (run m s = .ok s ∧ bounded u ∧ point u.a u.x u.y u.z u.d ∧ point u.a u.w u.v u.z u.d) ∨
    (run m s = .revert ∧ valid u = false) := by
  dsimp only
  rw [allWords]
  split
  next ok =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨⟨b,p⟩,q⟩ := ok
    have hd := (of_decide_eq_true b).2.2.2.2.2.2.2
    exact .inl ⟨rfl,b,certified hd p,certified hd q⟩
  next bad => exact .inr ⟨rfl,by simpa using bad⟩
end Proof.Guard
