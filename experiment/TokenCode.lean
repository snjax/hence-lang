import Fragment
import TokenProofs
namespace Fragment.Token
open ERC20
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

-- Half-open offsets in the two deployed runtimes. End at entry to LOG or REVERT code.
def start (typed : Bool) : List Nat :=
  if typed then blockAt typed 0x2cd 0x2db else blockAt plain 0x2cd 0x2db
def checkFunds (typed : Bool) : List Nat :=
  if typed then blockAt typed 0x307 0x32d else blockAt plain 0x30b 0x331
def commit (typed : Bool) : List Nat :=
  if typed then blockAt typed 0x32d 0x345 else blockAt plain 0x331 0x349
def cleanup (typed : Bool) : List Nat :=
  if typed then blockAt typed 0x325 0x32d else blockAt plain 0x329 0x331

def loadPc (t : Bool) : Nat := if t then 0x307 else 0x30b
def badPc (t : Bool) : Nat := if t then 0x345 else 0x21b
def putPc (t : Bool) : Nat := if t then 0x32d else 0x331
def endPc (t : Bool) : Nat := if t then 0x325 else 0x329
example : (blockAt plain 0x21b 0x21f : List Nat) = [0x5b,0x5f,0x80,0xfd] := rfl
example : (blockAt typed 0x345 0x35e : List Nat) =
    [0x5b,0x90,0x50,0x82,0x63,0xe4,0x50,0xd3,0x8c,0x5f,0x52,0x60,32,0x52,
     0x60,64,0x52,0x60,96,0x52,0x60,100,0x60,28,0xfd] := rfl

theorem start_step (t : Bool) (k b : Store) (s d n a m : Nat) (r : List Nat) :
    block k (start t) (s::d::n::r) b a m =
    if flag (d = 0) = 0 then
      if n = 0 then .next (n::s::d::r) b a m else .edge (loadPc t) (n::s::d::r) b a m
    else .edge (if t then 0x35e else 0x349) (n::s::d::r) b a m := by
  cases t <;> rfl

theorem guard_step (t : Bool) (k b : Store) (s d n a m : Nat) (r : List Nat) :
    block k (checkFunds t) (n::s::d::r) b a m =
    if flag (b (k s) < n) = 0 then
      if s ^^^ d = 0 then .edge 0x2db (n::s::d::r) b s 0
      else .edge (putPc t) (b (k s)::n::k s::n::s::d::r) b s 0
    else .edge (badPc t) (b (k s)::k s::n::s::d::r) b s 0 := by
  cases t <;> rfl

def written (k b : Store) (s d n : Nat) : Store :=
  let u := put b (k s) ((b (k s) + M - n) % M)
  put u (k d) ((u (k d) + n) % M)

theorem write_step (t : Bool) (k b : Store) (s d n a : Nat) (r : List Nat) :
    block k (commit t) (b (k s)::n::k s::n::s::d::r) b a 0 =
      .edge (endPc t) (0::n::0::n::s::d::r) (written k b s d n) d 0 := by
  cases t <;> rfl

theorem clean_step (t : Bool) (k b : Store) (s d n a m : Nat) (r : List Nat) :
    block k (cleanup t) (0::n::0::n::s::d::r) b a m =
    .edge 0x2db (n::s::d::r) b a m := by
  cases t <;> rfl

def through (k : Store) (pc : Nat) (code : List Nat) (state : Exit) : Exit :=
  match state with
  | .edge j stack b a m => if j = pc then block k code stack b a m else state
  | _ => state

def execute (t : Bool) (k b : Store) (s d n a m : Nat) (r : List Nat) :=
  block k (start t) (s::d::n::r) b a m
  |> through k (loadPc t) (checkFunds t)
  |> through k (putPc t) (commit t)
  |> through k (endPc t) (cleanup t)

theorem xor_zero (x y : Nat) : (x ^^^ y = 0) ↔ x = y := by
  constructor
  · intro h
    have w := congrArg (· ^^^ y) h
    simpa [Nat.xor_assoc] using w
  · rintro rfl
    exact Nat.xor_self _

theorem branch (t : Bool) (k b : Store) (s d n a m : Nat) (r : List Nat) (hd : d ≠ 0) :
    execute t k b s d n a m r =
    if n = 0 then .next (n::s::d::r) b a m
    else if b (k s) < n then .edge (badPc t) (b (k s)::k s::n::s::d::r) b s 0
    else if s = d then .edge 0x2db (n::s::d::r) b s 0
    else .edge 0x2db (n::s::d::r) (written k b s d n) d 0 := by
  unfold execute
  rw [start_step]
  have bad1 : badPc t ≠ putPc t := by cases t <;> decide
  have bad2 : badPc t ≠ endPc t := by cases t <;> decide
  have skip1 : 0x2db ≠ putPc t := by cases t <;> decide
  have skip2 : 0x2db ≠ endPc t := by cases t <;> decide
  by_cases hn : n = 0
  · simp [flag, hd, hn, through]
  by_cases h : b (k s) < n
  · simp [flag, hd, hn, through, guard_step, h, bad1, bad2]
  by_cases same : s = d
  · subst d
    simp [flag, hd, hn, through, guard_step, h, skip1, skip2]
  · simp [flag, hd, hn, through, guard_step, h, xor_zero, same, write_step, clean_step]

-- Lift successful writes to all accounts, assuming separation of the two slots
-- from every other live account and an upper bound from the fixed supply.
def viewOf (k b : Store) : Balances := fun a => b (k a.owner)

theorem writes_refine (k b : Store) (s d n : Nat) (hs : s ≠ 0) (hd : d ≠ 0)
    (hne : s ≠ d) (keys : ∀ i, (k i = k s ↔ i = s) ∧ (k i = k d ↔ i = d))
    (enough : n ≤ b (k s)) (limit : b (k s) + b (k d) ≤ supply) :
    transfer (viewOf k b) (viewOf k (written k b s d n)) ⟨s⟩ ⟨d⟩ n := by
  have bound : supply < M := by decide
  have sep : k d ≠ k s := fun eq => hne ((keys d).1.mp eq).symm
  have sub : (b (k s) + M - n) % M = b (k s) - n := by
    rw [show b (k s) + M - n = M + (b (k s) - n) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have add : (b (k d) + n) % M = b (k d) + n := Nat.mod_eq_of_lt (by omega)
  refine ⟨by simpa [zero] using hs, by simpa [zero] using hd, (Delta.pair ..).mpr ⟨enough, ?_⟩⟩
  rintro ⟨i⟩
  have ks : k i = k s ↔ i = s := (keys i).1
  have kd : k i = k d ↔ i = d := (keys i).2
  simp only [viewOf, written, put, sep, ite_false, add, sub, ks, kd, Protocol.Ref.mk.injEq]
  grind

-- The next instruction after the initial block is the event block at 0x2db.
def agrees (t : Bool) (k b : Store) (s d n : Nat) (r : List Nat) : Exit → Prop
  | .next stack c _ _ =>
    stack = n::s::d::r ∧ transfer (viewOf k b) (viewOf k c) ⟨s⟩ ⟨d⟩ n
  | .edge pc stack c _ _ =>
    if pc = 0x2db then
      stack = n::s::d::r ∧ transfer (viewOf k b) (viewOf k c) ⟨s⟩ ⟨d⟩ n
    else pc = badPc t ∧ c = b ∧ b (k s) < n
  | .invalid => False

theorem transfer_code (t : Bool) (k b : Store) (s d n a m : Nat) (r : List Nat)
    (hs : s ≠ 0) (hd : d ≠ 0)
    (keys : ∀ i, (k i = k s ↔ i = s) ∧ (k i = k d ↔ i = d))
    (limit : s ≠ d → b (k s) + b (k d) ≤ supply) :
    agrees t k b s d n r (execute t k b s d n a m r) := by
  rw [branch t k b s d n a m r hd]
  by_cases h0 : n = 0
  · simp [h0, agrees, transfer, zero, hs, hd]
  by_cases bad : b (k s) < n
  · have err : badPc t ≠ 0x2db := by cases t <;> decide
    simp [h0, bad, agrees, err]
  have enough := Nat.le_of_not_lt bad
  by_cases same : s = d
  · subst d
    simp [h0, bad, agrees, transfer, zero, hs, viewOf, enough]
  · simpa [h0, bad, same, agrees] using
      writes_refine k b s d n hs hd same keys enough (limit same)

#print axioms branch
#print axioms writes_refine
#print axioms transfer_code
end Fragment.Token
