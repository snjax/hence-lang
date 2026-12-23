import Hence.Core.Exec.Package
import Hence.Core.Exec.Call

/-! What a path knows about the lock.

The code compares the lock with zero and with the values that leave its method
open. So a path is tried with each listed value, and once with any other value.
A test that comes out differently excludes the value. -/
namespace Hence.Core
open EVM World World.Execution

/-- The values of the lock that a window or an open contract gives it. -/
def Package.listed (P : Package) : List Nat := 0 :: P.windows.map (·.1)

namespace Exec

/-- The values of the lock at which this way into the code is open. -/
def Way.doors (P : Package) (w : Way) : List Nat :=
  0 :: match w.method? with
  | some m => (P.windows.map (·.1)).filter fun v =>
      (P.windows.lookup v).any fun ms => (P.spec.methods.find? (·.canonical == m.canonical)).any (ms.contains ·.name)
  | none => []

def lockAt (g : Nat) : W := .tsel 0 (.lit g)

/-- The term is the value of the lock at entry. -/
def W.isLock (path : List Fact) (g : Nat) (w : W) : Bool :=
  w = lockAt g || match w with | .var i => .name i (lockAt g) ∈ path | _ => false

/-- Whether the lock `x` equals the literal `y`. -/
def W.matches (path : List Fact) (g : Nat) (listed : List Nat) (v : Option Nat) (x : W) : W → Option Bool
  | .lit n => if x.isLock path g then match v with
      | some m => some (m = n % modulus)
      | none => if n % modulus ∈ listed then some false else none
    else none
  | _ => none

/-- Whether a term is nonzero if the lock has the value `v`. Without `v` it has a
value outside of the list, which contains zero. -/
def W.truth (path : List Fact) (g : Nat) (listed : List Nat) (v : Option Nat) (w : W) : Option Bool :=
  if w.isLock path g then some (v.getD 1 != 0) else
  match w with
  | .un .iszero a => (a.truth path g listed v).map not
  | .bin .eq a b => (a.matches path g listed v b).or (b.matches path g listed v a)
  | .bin .or a b => match a.truth path g listed v, b.truth path g listed v with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .bin .and a b => match a.truth path g listed v, b.truth path g listed v with
    | some false, _ | _, some false => some false
    | _, _ => none
  | _ => none

/-- The path excludes this value of the lock, or every value outside of the list. -/
def Sym.bars (s : Sym) (g : Nat) (listed : List Nat) (v : Option Nat) : Bool :=
  s.path.any fun f => match f with
    | .test w b => w.truth s.path g listed v == some (!b)
    | _ => false

/-- Checked by computation. The path is only taken while this way is open. -/
def Leaf.free (P : Package) (doors : List Nat) (l : Leaf) : Bool :=
  match P.guard with
  | none => true
  | some g => g < modulus && l.state.bars g P.listed none &&
    P.listed.all fun v => v ∈ doors || l.state.bars g P.listed (some v)

/-- The path is only taken while this way is closed. -/
def Leaf.held (P : Package) (doors : List Nat) (l : Leaf) : Bool :=
  match P.guard with
  | none => false
  | some g => g < modulus && doors.all fun v => l.state.bars g P.listed (some v)

/-- The last value that the path gave to the lock is the one it had at entry. -/
def Leaf.restores (P : Package) (doors : List Nat) (g : Nat) (l : Leaf) : Bool :=
  match l.state.twrites with
  | [] => true
  | ws@((_,w) :: _) => ws.all (fun w => w.1.num? = some g) && (w.isLock l.state.path g ||
      match w.num? with
      | some n => doors.all fun v => v = n || l.state.bars g P.listed (some v)
      | none => false)

/-- Checked by computation. The lock has its old value at the end, and nobody gets
past it while it is taken. -/
def Leaf.locked (P : Package) (doors : List Nat) (l : Leaf) : Bool :=
  match P.guard with
  | none => l.state.twrites.isEmpty
  | some g => g < modulus && (l.kind != .returned || l.restores P doors g) &&
    (l.free P doors || l.kind = .reverted && l.data.isEmpty)

/-! ### Soundness -/

section
variable [H : Hash] {σ : Val} {s : Sym} {g : Nat} {listed : List Nat} {path : List Fact}

/-- The lock has the value `v`, or one outside of the list. -/
def Status (σ : Val) (g : Nat) (listed : List Nat) : Option Nat → Prop
  | some n => σ.tstore 0 g = n
  | none => σ.tstore 0 g ∉ listed

omit H in
theorem isLock_den [Hash] (small : g < modulus) (holds : ∀ f ∈ path, f.holds σ) {w : W} (h : w.isLock path g = true) :
    w.den σ = σ.tstore 0 g := by
  have e : (lockAt g).den σ = σ.tstore 0 g := by simp only [lockAt,W.den,Nat.mod_eq_of_lt small]
  unfold W.isLock at h
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact e
  · split at h
    · have := holds _ (of_decide_eq_true h)
      exact Eq.trans this e
    · contradiction

omit H in
theorem lock_truth [Hash] (small : g < modulus) (zero : 0 ∈ listed) (holds : ∀ f ∈ path, f.holds σ) {v : Option Nat}
    (is : Status σ g listed v) {w : W} (l : w.isLock path g = true) : (w.den σ ≠ 0 ↔ (v.getD 1 != 0) = true) := by
  rw [isLock_den small holds l]
  cases v with
  | some n => rw [show σ.tstore 0 g = n from is]; simp
  | none => exact ⟨fun _ => rfl,fun _ e => is (by rw [e]; exact zero)⟩

omit H in
theorem matches_den [Hash] (small : g < modulus) (holds : ∀ f ∈ path, f.holds σ) {v : Option Nat}
    (is : Status σ g listed v) {x y : W} {b : Bool} (h : x.matches path g listed v y = some b) :
    (x.den σ = y.den σ ↔ b = true) := by
  unfold W.matches at h
  split at h <;> try contradiction
  next n =>
  split at h <;> try contradiction
  next l =>
  rw [isLock_den small holds l,W.den]
  cases v with
  | some m =>
    cases h
    rw [show σ.tstore 0 g = m from is,decide_eq_true_eq]
  | none =>
    dsimp only at h
    split at h <;> cases h
    next m => exact ⟨fun e => absurd (e ▸ m) is,nofun⟩

omit H in
theorem truth_den [Hash] (small : g < modulus) (zero : 0 ∈ listed) (holds : ∀ f ∈ path, f.holds σ) {v : Option Nat}
    (is : Status σ g listed v) {w : W} : ∀ {b : Bool}, w.truth path g listed v = some b → (w.den σ ≠ 0 ↔ b = true) := by
  have off {n : Nat} {b : Bool} (h : n ≠ 0 ↔ b = true) (e : b = false) : n = 0 :=
    Classical.not_not.mp fun z => by have := h.mp z; rw [e] at this; contradiction
  induction w with
  | un op a ih =>
    intro b h
    unfold W.truth at h
    split at h
    · next l => cases h; exact lock_truth small zero holds is l
    cases op with
    | not => contradiction
    | iszero =>
      obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
      have this := ih hc
      rw [W.den,Un.eval]
      cases c
      · rw [off this rfl]; decide
      · rw [show flag (a.den σ = 0) = 0 from (flag_zero _).mpr (this.mpr rfl)]; decide
  | bin op x y ihx ihy =>
    intro b h
    unfold W.truth at h
    split at h
    · next l => cases h; exact lock_truth small zero holds is l
    cases op <;> dsimp only at h <;> try contradiction
    case eq =>
      rw [W.den,Bin.eval,Ne,flag_zero,Classical.not_not]
      rcases Option.or_eq_some_iff.mp h with h | ⟨_,h⟩
      · exact matches_den small holds is h
      · exact Iff.trans eq_comm (matches_den small holds is h)
    case or =>
      rw [W.den,Bin.eval,Ne,Nat.or_eq_zero_iff]
      cases ex : x.truth path g listed v with
      | none =>
        cases ey : y.truth path g listed v with
        | none => rw [ex,ey] at h; contradiction
        | some d => rw [ex,ey] at h; cases d <;> cases h; exact ⟨fun _ => rfl,fun _ z => (ihy ey).mpr rfl z.2⟩
      | some c =>
        cases c
        · cases ey : y.truth path g listed v with
          | none => rw [ex,ey] at h; contradiction
          | some d =>
            rw [ex,ey] at h
            cases d <;> cases h
            · exact ⟨fun z => absurd ⟨off (ihx ex) rfl,off (ihy ey) rfl⟩ z,nofun⟩
            · exact ⟨fun _ => rfl,fun _ z => (ihy ey).mpr rfl z.2⟩
        · rw [ex] at h; cases h; exact ⟨fun _ => rfl,fun _ z => (ihx ex).mpr rfl z.1⟩
    case and =>
      rw [W.den,Bin.eval]
      have left (e : x.truth path g listed v = some false) : (x.den σ &&& y.den σ ≠ 0 ↔ false = true) := by
        rw [off (ihx e) rfl,Nat.zero_and]; exact ⟨fun z => absurd rfl z,nofun⟩
      have right (e : y.truth path g listed v = some false) : (x.den σ &&& y.den σ ≠ 0 ↔ false = true) := by
        rw [off (ihy e) rfl,Nat.and_zero]; exact ⟨fun z => absurd rfl z,nofun⟩
      cases ex : x.truth path g listed v with
      | none =>
        cases ey : y.truth path g listed v with
        | none => rw [ex,ey] at h; contradiction
        | some d => rw [ex,ey] at h; cases d <;> cases h; exact right ey
      | some c =>
        cases c
        · rw [ex] at h; cases h; exact left ex
        · cases ey : y.truth path g listed v with
          | none => rw [ex,ey] at h; contradiction
          | some d => rw [ex,ey] at h; cases d <;> cases h; exact right ey
  | _ =>
    intro b h
    unfold W.truth at h
    split at h
    · next l => cases h; exact lock_truth small zero holds is l
    · contradiction

omit H in
theorem bars_sound [Hash] (small : g < modulus) (zero : 0 ∈ listed) (path : s.holds σ) {v : Option Nat}
    (h : s.bars g listed v = true) : ¬ Status σ g listed v := by
  intro is
  obtain ⟨f,mem,h⟩ := List.any_eq_true.mp h
  split at h
  · next w b =>
    have t := truth_den small zero path is (by simpa using h)
    have f := path _ mem
    cases b
    · have f : w.den σ = 0 := f
      exact absurd f (t.mpr rfl)
    · have f : w.den σ ≠ 0 := f
      exact absurd (t.mp f) (by decide)
  · contradiction

variable {P : Package} {doors : List Nat} {l : Leaf}

/-- This way into the code is open when the frame starts. -/
def _root_.Hence.Core.Package.Opens (P : Package) (doors : List Nat) (σ : Val) : Prop :=
  ∀ g, P.guard = some g → σ.tstore 0 g ∈ doors

omit H in
theorem Leaf.free_opens [Hash] (h : l.free P doors = true) (path : l.state.holds σ) : P.Opens doors σ := by
  intro g guard
  unfold Leaf.free at h
  rw [guard] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨small,other⟩,each⟩ := h
  have zero : 0 ∈ P.listed := List.mem_cons_self
  have mem := Classical.not_not.mp (bars_sound small zero path other)
  exact (each _ mem).resolve_right fun b => bars_sound small zero path b rfl

omit H in
theorem Leaf.held_shut [Hash] (h : l.held P doors = true) (path : l.state.holds σ) : ¬ P.Opens doors σ := by
  intro opens
  unfold Leaf.held at h
  split at h
  · contradiction
  next g guard =>
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact bars_sound h.1 List.mem_cons_self path (h.2 _ (opens g guard)) rfl

omit H in
theorem over_other [Hash] {ws : Writes} {g : Nat} {f : Nat → Nat} (h : ws.all (fun w => w.1.num? = some g) = true)
    {k : Nat} (ne : k ≠ g) : Writes.over σ ws f k = f k := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change (if k = w.1.den σ then w.2.den σ else Writes.over σ ws f k) = _
    rw [num_den (ρ := σ) h.1,ite_eq_right ne]
    exact ih h.2

omit H in
/-- Transient storage at the end is that at entry. -/
theorem Leaf.restores_sound [Hash] (h : l.restores P doors g = true) (small : g < modulus) (guard : P.guard = some g)
    (path : l.state.holds σ) (opens : P.Opens doors σ) :
    l.state.twrites.over σ (σ.tstore 0) = σ.tstore 0 := by
  unfold Leaf.restores at h
  split at h
  · next e => rw [e]; rfl
  · next k w ws e =>
    rw [Bool.and_eq_true] at h
    obtain ⟨all,last⟩ := h
    rw [e]
    funext x
    by_cases same : x = g
    · subst same
      have key : k.den σ = x := by
        simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at all
        exact num_den all.1
      change (if x = k.den σ then w.den σ else _) = _
      rw [ite_eq_left key.symm]
      rw [Bool.or_eq_true] at last
      rcases last with lock | last
      · exact isLock_den small path lock
      · split at last
        · next n num =>
          rw [num_den num]
          simp only [List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at last
          exact ((last _ (opens x guard)).resolve_right fun b =>
            bars_sound small List.mem_cons_self path b rfl).symm
        · contradiction
    · exact over_other all same

end

end Exec
end Hence.Core
