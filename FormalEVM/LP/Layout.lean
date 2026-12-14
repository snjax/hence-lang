import FormalEVM.DSL.LP.Execution
import FormalEVM.EVM.Storage

namespace FormalEVM.LP
open EVM
set_option maxHeartbeats 500000

abbrev Scope := Nat → Nat → Prop

def units (a : Nat) := 2 + a
def limit (a b : Nat) := 2^161 ||| keccak (write 32 a ++ write 32 b)

theorem units_lt {a : Nat} (h : a < 2^160) : units a < 2^161 := by
  unfold units
  omega

theorem limit_ge (a b : Nat) : 2^161 ≤ limit a b := Nat.left_le_or

theorem limit_lt (a b : Nat) : limit a b < modulus :=
  Nat.or_lt_two_pow (by decide) (keccak_lt _)

theorem distinct {a : Nat} (addr : a < 2^160) (b c : Nat) : units a ≠ limit b c :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (units_lt addr) (limit_ge b c))

theorem unitKey {a : Nat} (addr : a < 2^160) : (2+a)%modulus = units a :=
  Nat.mod_eq_of_lt (Nat.lt_trans (units_lt addr) (by decide))

def Separate (live : Scope) : Prop :=
  ∀ ⦃a b c d⦄, live a b → live c d → limit a b = limit c d → a = c ∧ b = d

/-- All balances are represented. Only the queried and written approval
    pairs need storage separation, even across a sequence of calls. -/
structure Represents (live : Scope) (t : Storage.State) (s : DSL.State) : Prop where
  total : t.current 1 = DSL.LP.supply s
  funds : ∀ a, a < 2^160 → t.current (units a) = DSL.LP.balance s a
  limits : ∀ a b, live a b → t.current (limit a b) = DSL.LP.allowance s a b

variable {live : Scope} {t u : Storage.State} {s : DSL.State} {a b n : Nat}

theorem Represents.empty (live : Scope) : Represents live {} DSL.empty :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Represents.same (h : Represents live t s) (eq : u.current = t.current) :
    Represents live u s := by
  constructor
  · rw [eq,h.total]
  · intro x hx; rw [eq,h.funds x hx]
  · intro x y xy; rw [eq,h.limits x y xy]

theorem Represents.approve (h : Represents live t s) (sep : Separate live) (pair : live a b)
    (e : Storage.Env) (val : Nat) :
    Represents live (t.store e (limit a b) val) (DSL.LP.approve s a b val) := by
  constructor
  · have large := limit_ge a b
    rw [Storage.State.store_other _ _ (show 1 ≠ limit a b by omega),h.total,DSL.LP.supply_approve]
  · intro x hx
    rw [Storage.State.store_other _ _ (distinct hx a b),h.funds x hx,DSL.LP.balance_approve]
  · intro x y xy
    rw [DSL.LP.allowance_approve]
    by_cases same : limit x y = limit a b
    · obtain ⟨rfl,rfl⟩ := sep xy pair same
      simp
    · rw [Storage.State.store_other _ _ same,h.limits x y xy]
      exact (ite_eq_right (by rintro ⟨rfl,rfl⟩; contradiction)).symm

def debited (t : Storage.State) (e : Storage.Env) (a n : Nat) :=
  (t.touch (units a)).store e (units a) (t.current (units a) - n)

def credited (u : Storage.State) (e : Storage.Env) (b n : Nat) :=
  (u.touch (units b)).store e (units b) (n + u.current (units b))

def moved (t : Storage.State) (e : Storage.Env) (a b n : Nat) :=
  credited (debited t e a n) e b n

private def reduced (s : DSL.State) (a n : Nat) :=
  DSL.replace s (.field "units" a) (DSL.LP.balance s a - n)

private theorem readReduced (h : Represents live t s) (ha : a < 2^160) (e : Storage.Env)
    (x : Nat) (hx : x < 2^160) :
    (debited t e a n).current (units x) = DSL.LP.balance (reduced s a n) x := by
  by_cases same : x = a
  · subst x
    simp [debited, reduced,DSL.LP.balance,DSL.replace,h.funds a ha]
  have ne : units x ≠ units a := by simpa [units] using same
  rw [debited,Storage.State.store_other _ _ ne]
  change t.current (units x) = _
  simp [h.funds x hx, reduced,DSL.LP.balance,DSL.replace,Ne.symm same]

theorem creditFits (h : Represents live t s) (v : DSL.LP.Valid s)
    (ha : a < 2^160) (hb : b < 2^160) (funded : n ≤ DSL.LP.balance s a) (e : Storage.Env) :
    n + (debited t e a n).current (units b) < modulus := by
  rw [readReduced h ha e b hb,Nat.add_comm]
  have fits := (v.transfer b funded).balance b
  simpa only [DSL.LP.transfer, DSL.move, DSL.credit, DSL.replace,ite_true,
    reduced, DSL.LP.balance] using fits

theorem Represents.move (h : Represents live t s) (ha : a < 2^160) (hb : b < 2^160)
    (e : Storage.Env) (val : Nat) :
    Represents live (moved t e a b val) (DSL.LP.transfer s a b val) := by
  constructor
  · have low : ∀ z, 1 ≠ units z := by intro z; unfold units; omega
    rw [moved,credited,Storage.State.store_other _ _ (low b),DSL.LP.supply_transfer]
    change (debited t e a val).current 1 = _
    rw [debited,Storage.State.store_other _ _ (low a)]
    exact h.total
  · intro x hx
    by_cases same : x = b
    · subst x
      rw [moved,credited,Storage.State.store_at,readReduced h ha e b hb,Nat.add_comm]
      simp [DSL.LP.transfer,DSL.move,DSL.credit,DSL.replace,DSL.LP.balance,reduced]
    have ne : units x ≠ units b := by simpa [units] using same
    rw [moved,credited,Storage.State.store_other _ _ ne]
    change (debited t e a val).current (units x) = _
    rw [readReduced h ha e x hx]
    simp [DSL.LP.transfer,DSL.move,DSL.credit,DSL.replace,DSL.LP.balance,reduced,Ne.symm same]
  · intro x y xy
    rw [moved,credited,Storage.State.store_other _ _ (Ne.symm (distinct hb x y)),DSL.LP.allowance_transfer]
    change (debited t e a val).current (limit x y) = _
    rw [debited,Storage.State.store_other _ _ (Ne.symm (distinct ha x y))]
    exact h.limits x y xy

end FormalEVM.LP
