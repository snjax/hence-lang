import Init

/-! Collision-free layout for one binary relation over two independent 160-bit domains.
A permanent positive column ID is allocated on demand. ID 0 always reads zero. -/
namespace Hence.IR.Auto.Relation
abbrev Memory := Nat → Nat
abbrev Table := Nat → Nat → Nat
abbrev Addr (x : Nat) := x < 2^160
def capacity := 2^95 - 2
def top := 2^255 - 1
def index (y : Nat) := 2^240 + y
def slot (i x : Nat) := (2^95 + i) * 2^160 + x
def read (m : Memory) (x y : Nat) := m (slot (m (index y)) x)
def put (m : Memory) (k n : Nat) : Memory := fun j => if j = k then n else m j

structure Valid (cap : Nat) (m : Memory) (a : Table) : Prop where
  allowed : cap ≤ capacity
  size : m top ≤ cap
  bound : ∀ y, Addr y → m (index y) ≤ m top
  unique : ∀ x y, Addr x → Addr y → m (index x) ≠ 0 → m (index x) = m (index y) → x = y
  clear : ∀ i x, i ≤ cap → Addr x → i = 0 ∨ m top < i → m (slot i x) = 0
  exact : ∀ x y, Addr x → Addr y → read m x y = a x y
  width : ∀ x y, Addr x → Addr y → a x y < 2^256

variable {cap : Nat} {a b : Table} {m : Memory} {x y z n i j : Nat}

theorem range (i : Nat) (u : Addr x) (v : Addr y) (h : i ≤ capacity) :
    256 * 2^160 < index y ∧ index y < top ∧ top < slot i x ∧ slot i x < 2^256 - 2^160 := by
  unfold index top slot capacity Addr at *
  omega

private theorem idx (v : Addr y) : index y ≠ top := Nat.ne_of_lt (range 0 v v (by decide)).2.1
private theorem ix : index x = index y ↔ x = y := by simp [index]
private theorem sep (i x : Nat) (v : Addr y) : index y ≠ slot i x ∧ top ≠ slot i x := by
  unfold index top slot Addr at *
  omega
private theorem inj (u : Addr x) (v : Addr y) : slot i x = slot j y ↔ x = y ∧ i = j := by
  unfold slot Addr at *
  omega

theorem initial (h : cap ≤ capacity) : Valid cap (fun _ => 0) (fun _ _ => 0) := by
  constructor <;> simp [read,h]

def extend (m : Memory) (y : Nat) := put (put m top (m top + 1)) (index y) (m top + 1)

private theorem grow (h : Valid cap m a) (v : Addr y) (space : m top < cap)
    (miss : m (index y) = 0) : Valid cap (extend m y) a := by
  have up : extend m y top = m top + 1 := by simp [extend,put,(idx v).symm]
  have ids (z) (w : Addr z) : extend m y (index z) = if z = y then m top + 1 else m (index z) := by
    simp [extend,put,ix,idx w]
  have untouched (i z) : extend m y (slot i z) = m (slot i z) := by
    simp [extend,put,(sep i z v).1.symm,(sep i z v).2.symm]
  refine ⟨h.allowed,up ▸ ?_,?_,?_,?_,?_,h.width⟩
  · omega
  · intro z w
    rw [ids z w, up]
    have := h.bound z w
    split <;> omega
  · intro r s u w
    rw [ids r u,ids s w]
    have := h.bound r u
    have := h.bound s w
    split <;> split <;> first | omega | exact h.unique r s u w
  · intro i x le u fresh
    rw [untouched]
    exact h.clear i x le u (by omega)
  · intro x z u w
    rw [← h.exact x z u w]
    unfold read
    rw [ids z w, untouched]
    split
    · subst z
      rw [miss, h.clear _ _ space u (.inr (Nat.lt_succ_self _)), h.clear 0 x (by omega) u (.inl rfl)]
    · rfl

def changed (a b : Table) (x y : Nat) :=
  ∀ r s, Addr r → Addr s → ¬(r = x ∧ s = y) → b r s = a r s

def write (m : Memory) (x y n : Nat) := put m (slot (m (index y)) x) n

private theorem update (h : Valid cap m a) (u : Addr x) (v : Addr y)
    (frame : changed a b x y) (fits : b x y < 2^256)
    (live : m (index y) ≠ 0 ∨ b x y = 0) : Valid cap (write m x y (b x y)) b := by
  let t := write m x y (b x y)
  have size : t top = m top := by simp [t,write,put,(sep (m (index y)) x v).2]
  have ids (s) (w : Addr s) : t (index s) = m (index s) := by
    simp [t,write,put,(sep (m (index y)) x w).1]
  change Valid cap t b
  refine ⟨h.allowed,by rw [size]; exact h.size,?_,?_,?_,?_,?_⟩
  · intro s w
    rw [size,ids s w]
    exact h.bound s w
  · intro r s p w
    rw [ids r p,ids s w]
    exact h.unique r s p w
  · intro i r le p fresh
    rw [size] at fresh
    have := h.bound y v
    simp only [t,write,put,inj p u]
    split
    · omega
    · exact h.clear i r le p fresh
  · intro r s p w
    unfold read
    rw [ids s w]
    simp only [t,write,put,inj p u]
    by_cases target : r = x ∧ s = y
    · obtain ⟨rfl,rfl⟩ := target
      simp
    rw [frame r s p w target, ← h.exact r s p w]
    split
    · rename_i eq
      have zero : m (index s) = 0 := by
        apply Classical.byContradiction
        intro nz
        exact target ⟨eq.1,h.unique s y w v nz eq.2⟩
      have val : b x y = 0 := by omega
      unfold read
      rw [zero,h.clear 0 r (by omega) p (.inl rfl),val]
    · rfl
  · intro r s p w
    by_cases target : r = x ∧ s = y
    · obtain ⟨rfl,rfl⟩ := target
      exact fits
    rw [frame r s p w target]
    exact h.width r s p w

/-- The only two metadata writes occur together for the first positive value of a column.
    The sentinel slot for an unregistered column may only ever receive zero. -/
def Full (cap : Nat) (m : Memory) (y n : Nat) :=
  m top = cap ∧ m (index y) = 0 ∧ n ≠ 0

def store (cap : Nat) (m : Memory) (x y n : Nat) : Option Memory :=
  if m (index y) = 0 ∧ n ≠ 0 then
    if m top = cap then none else some (write (extend m y) x y n)
  else some (write m x y n)

/-- Physical key frame at one operation. A failed store commits no changes.
    Independent scalar and field storage belongs below the index region. -/
def Frame (m t : Memory) (x y n : Nat) :=
  ∀ k, t k ≠ m k →
    k = slot (t (index y)) x ∨ (m (index y) = 0 ∧ n ≠ 0 ∧ (k = top ∨ k = index y))

theorem store_frame {t : Memory} (v : Addr y) (done : store cap m x y n = some t) :
    Frame m t x y n := by
  unfold store at done
  split at done
  · rename_i reserve
    split at done
    · contradiction
    cases done
    intro k touched
    simp only [write, put, (sep _ x v).1, ↓reduceIte]
    simp [extend,put]
    simp [write,put,extend] at touched
    split at touched <;> simp_all
    split at touched <;> simp_all
  · cases done
    intro k touched
    simp only [write,put,(sep _ x v).1, ↓reduceIte]
    simp only [write,put] at touched
    split at touched <;> simp_all

theorem store_refines (h : Valid cap m a) (u : Addr x) (v : Addr y)
    (frame : changed a b x y) (fits : b x y < 2^256) :
    (store cap m x y (b x y) = none ↔ Full cap m y (b x y)) ∧
    ∀ t, store cap m x y (b x y) = some t → Valid cap t b := by
  constructor
  · unfold store Full
    split <;> simp_all
  intro t done
  unfold store at done
  split at done
  · rename_i reserve
    split at done
    · contradiction
    cases done
    have space := h.size
    exact update (grow h v (by omega) reserve.1) u v frame fits (.inl (by simp [extend,put]))
  · cases done
    exact update h u v frame fits (by omega)
end Hence.IR.Auto.Relation
