import FormalEVM.DSL.Service.Semantics

/-! Finite-support evaluation of the relational DSL. The book starts empty,
contains at most one entry per key, and keeps zero writes for storage checks.
Every simultaneous update is grouped by evaluated key before choosing values.
Only one free coordinate per conservation equation is inferred. Fail closed
on other systems, including universal predicates without a finite checker. -/
namespace FormalEVM.IR.Auto.Batch.ServiceState
open DSL

abbrev Book := List (Key × Nat)

def read (s : Book) : State := fun k => (s.lookup k).getD 0

private def set (s : Book) (k : Key) (v : Nat) : Book :=
  (k,v) :: s.filter (·.1 != k)

private def sum (s : Book) (name : String) : Nat :=
  s.foldl (fun n p => match p.1 with
    | .field f _ => if f == name then n + p.2 else n
    | _ => n) 0

/-- All addresses at which a direct field or relation lookup might differ from
    zero, including both columns of the latter. -/
private def owners : Key → List Nat
  | .scalar _ => []
  | .field _ x => [x]
  | .relation _ x y => [x,y]

private def support (s : Book) := (s.flatMap (owners ·.1)).eraseDups

private theorem off {s : Book} {x : Nat} (hx : x ∉ support s) (a : Ambient)
    {k : Key} (member : x ∈ owners k) : a.inject (read s) k = 0 := by
  have missing : s.lookup k = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair hp
    simp only [bne_iff_ne]
    rintro rfl
    exact hx (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨pair,hp,member⟩))
  cases k with
  | scalar => simp [owners] at member
  | field | relation => simp [Ambient.inject, read, missing]

/-- The quantified account may appear only as a lookup key. For example
    comparing its numeric address to an arbitrary scalar would distinguish
    two accounts having identical entries. -/
private def uniform : Expr → Bool
  | .lit _ | .addr _ | .byte _ | .boolean _ | .scalar _ => true
  | .field _ x => x == .arg 0 || uniform x
  | .relation _ x y => (x == .arg 0 || uniform x) && (y == .arg 0 || uniform y)
  | .add x y | .mul x y | .sub x y | .div x y
  | .eq x y | .ne x y | .le x y | .lt x y => uniform x && uniform y
  | _ => false

private def atOwner (a : Ambient) (s : Book) (x : Nat) : Context :=
  {read := a.inject (read s), args := [x]}

private theorem agree (p : Expr) (a : Ambient) (s : Book)
    {u v : Nat} (hu : u ∉ support s) (hv : v ∉ support s)
    (h : uniform p) : p.eval (atOwner a s u) = p.eval (atOwner a s v) := by
  have field (n : String) (w : Nat) (hw : w ∉ support s) :
      (atOwner a s w).read (.field n w) = 0 :=
    off hw a (k := .field n w) (by simp [owners])
  have left (n : String) (w z : Nat) (hw : w ∉ support s) :
      (atOwner a s w).read (.relation n w z) = 0 :=
    off hw a (k := .relation n w z) (by simp [owners])
  have right (n : String) (w z : Nat) (hw : w ∉ support s) :
      (atOwner a s w).read (.relation n z w) = 0 :=
    off hw a (k := .relation n z w) (by simp [owners])
  have arg (w : Nat) : (Expr.arg 0).eval (atOwner a s w) = some w := rfl
  induction p <;> simp only [uniform, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.false_eq_true] at h
  case field n x ih =>
    rcases h with rfl|hx
    · rw [Expr.eval, arg, Expr.eval, arg]
      simp [field _ _ hu, field _ _ hv]
    · rw [Expr.eval, Expr.eval, ih hx]; rfl
  case relation n x y ix iy =>
    rw [Expr.eval, Expr.eval]
    rcases h with ⟨rfl|hx,rfl|hy⟩
    · simp [arg, left _ _ _ hu, left _ _ _ hv]
    · rw [iy hy]; simp [arg, left _ _ _ hu, left _ _ _ hv]
    · rw [ix hx]; simp [arg, right _ _ _ hu, right _ _ _ hv]
    · rw [ix hx,iy hy]; rfl
  all_goals first | contradiction | rfl | (
    rename_i x y ix iy
    rw [Expr.eval, Expr.eval, ix h.1, iy h.2])

/-- This representative is used only for `Expr.eval`, where arguments are Nat.
    It need not be an ABI address and cannot alias any existing entry. -/
private def fresh (xs : List Nat) := (xs.max?.getD 0) + 1

private theorem fresh_not_mem (xs : List Nat) : fresh xs ∉ xs := by
  unfold fresh
  cases h : xs.max? with
  | none => simp [List.max?_eq_none_iff.mp h]
  | some n => exact fun mem => Nat.not_succ_le_self n ((List.max?_eq_some_iff.mp h).2 _ mem)

def checkEvery (a : Ambient) (s : Book) (p : Expr) : Except String Unit :=
  let xs := support s
  let ok := fun x => p.eval (atOwner a s x) == some 1
  if !uniform p then .error "unsupported universal invariant"
  else if !ok (fresh xs) then .error "universal invariant outside support"
  else if xs.all (fun x => !Ty.address.fits x || ok x) then .ok ()
  else .error "universal invariant on stored account"

theorem checkEvery_sound {a : Ambient} {s : Book} {p : Expr}
    (h : checkEvery a s p = .ok ()) : (Invariant.every p).holdsAt (a.inject (read s)) := by
  simp only [checkEvery] at h
  iterate 3 split at h <;> try contradiction
  rename_i allowed unknown known
  intro x hx
  change p.eval (atOwner a s x) = some 1
  by_cases mem : x ∈ support s
  · simpa [Ty.fits, hx] using List.all_eq_true.mp known x mem
  · rw [agree p a s mem (fresh_not_mem _) (by simpa using allowed)]
    simpa using unknown

private def checkInvariant (a : Ambient) (s : Book) (i : Invariant) : Except String Unit := do
  let ctx : Context := {read := a.inject (read s)}
  match i with
  | .holds p => unless p.eval ctx == some 1 do throw "predicate invariant"
  | .sum f total =>
    unless total.eval ctx == some (sum s f) do throw s!"sum invariant on {f}"
  | .every p => checkEvery a s p

def validate (c : Contract) (a : Ambient) (s : Book) : Except String Unit := do
  for name in c.addresses do
    unless Ty.address.fits (a.inject (read s) (.scalar name)) do throw s!"invalid address {name}"
  forM c.invariants (checkInvariant a s)

/-- The finite check implies the original universal quantifier on all 160-bit
    accounts. No assumption about the size or uniqueness of the book is needed. -/
theorem validate_every {c : Contract} {a : Ambient} {s : Book} {p : Expr}
    (checked : validate c a s = .ok ()) (member : .every p ∈ c.invariants) :
    (Invariant.every p).holdsAt (a.inject (read s)) := by
  have all : forM c.invariants (checkInvariant a s) = .ok () := by
    simp only [validate, bind, Except.bind] at checked
    split at checked <;> first | contradiction | exact checked
  clear checked
  apply checkEvery_sound
  generalize c.invariants = xs at *
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.forM_cons] at all
    cases h : checkInvariant a s i <;> rw [h] at all
    · contradiction
    rcases List.mem_cons.mp member with rfl|later
    · exact h
    · exact ih later all

private def writable : Key → Bool
  | .scalar name => !["$balance","$value","$self","$timestamp"].contains name
  | .field _ a => Ty.address.fits a
  | .relation _ a b => Ty.address.fits a && Ty.address.fits b

/-- Infer a missing base by conservation of a field. Validate the complete
result after solving, including constraints, credits to the same owner and
the possibility that the total itself has changed. -/
def solve (c : Contract) (a : Ambient) (s : Book) (us : List Update) :
    Except String Book := do
  let mut next := s
  let mut free : List (String × Key × Equation) := []
  for k in (us.map Update.target).eraseDups do
    unless writable k do throw "invalid write key"
    let eq := equation k us
    if eq.bases == [none] then
      let .field f _ := k | throw "no field total for unknown"
      if free.any (·.1 == f) then throw s!"multiple unknowns in {f}"
      free := (f,k,eq) :: free
      next := set next k 0
    else
      let some n := eq.known (read s k) | throw "unresolved assignment"
      next := set next k n
  for (f,k,eq) in free do
    let totals := c.invariants.filterMap fun i => match i with
      | .sum name e => if name == f then some e else none
      | _ => none
    let total :: _ := totals | throw s!"missing sum invariant on {f}"
    let some n := total.eval {read := a.inject (read next)} | throw "undefined sum"
    let rest := sum next f
    if n < rest + eq.plus then throw s!"infeasible sum on {f}"
    let finish := n - rest
    for (args,p) in eq.constraints do
      unless p.eval {args := finish :: args} == some 1 do throw "unsatisfied constraint"
    next := set next k finish
  validate c a next
  return next

end FormalEVM.IR.Auto.Batch.ServiceState
