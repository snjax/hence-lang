import Hence.DSL.Footprint
import Hence.DSL.Determinism
import Hence.DSL.Property
import Hence.DSL.Conservation

namespace Hence.DSL.Property

/-- Check once for the entire method, regardless of the number of branches. -/
def explicitWrites (m : Method) : Bool :=
  m.body.all fun r => match r.clause with
    | .write _ .unknown => false
    | _ => true

theorem explicitResult {m : Method} {d : Contract} (ok : explicitWrites m = true) :
    m.Determined d := by
  intro c replies p run a b left right
  unfold Plan.realizes at left right
  cases status : p.result <;> simp only [status] at left right
  case failure => exact left.symm.trans right
  funext k
  apply left.1.agree right.1
  intro hole
  suffices ∀ r ∈ m.body, Footprint.Allows (fun u => u ≠ .unknown k) r.clause from
    Footprint.allUpdates this run _ hole rfl
  intro r mem
  have known := List.all_eq_true.mp ok r mem
  cases eq : r.clause with
  | write e eff =>
    rw [eq] at known
    intro ctx j u _ h
    cases eff <;> simp [Change.update] at known h
    all_goals obtain ⟨_,_,rfl⟩ := h; simp
  | _ => exact True.intro

/-- Reduce the post-state question to the equations of the active branch.
    Writes establishes the update list from the method itself. -/
def Resolves (d : Contract) (m : Method) : Prop :=
  ∀ c, ∃ us, Writes c m.body us ∧
    ∀ a b, d.invariant a → d.invariant b → Equations us c.read a → Equations us c.read b → a = b

theorem Resolves.sound {d : Contract} {m : Method} (solve : Resolves d m) :
    m.Determined d := by
  intro c rs p run a b left right
  unfold Plan.realizes at left right
  cases ok : p.result <;> simp only [ok] at left right
  case failure => exact left.symm.trans right
  obtain ⟨us,writes,proof⟩ := solve c
  obtain ⟨eq,_⟩ := Writes.success run ok writes
  rw [eq] at left right
  exact proof a b left.2 right.2 left.1 right.1

/-- A conserved total determines the only cell left unspecified, even when
    another write aliases its owner. -/
theorem fieldResult {a b : State} {f : String} {addr n : Nat}
    (ha : FieldTotal a f n) (hb : FieldTotal b f n)
    (same : ∀ k, k ≠ .field f addr → a k = b k) : a = b := by
  obtain ⟨m,tm,eq⟩ := ha.update (owner := addr) (b := b)
    (fun i ne => (same _ (by simp [Ne.symm ne])).symm)
  rw [tm.unique hb] at eq
  funext k
  by_cases h : k = .field f addr
  · subst k; exact Nat.add_left_cancel eq
  · exact same k h

/-- Distinct natural results lie at least one step apart in a scaled band. -/
theorem gap (x y w : Nat) :
    x = y ∨ w * x + w ≤ w * y ∨ w * y + w ≤ w * x := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact .inr (.inl (by simpa [Nat.mul_succ] using Nat.mul_le_mul_left w h))
  · exact .inl h
  · exact .inr (.inr (by simpa [Nat.mul_succ] using Nat.mul_le_mul_left w h))

end Hence.DSL.Property
