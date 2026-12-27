import Hence.Core.Spec.Sum

/-!
What a contract owes all its users together, when no field adds it up. The statement speaks of every finite group of them. A call touches a few
records. What it changes for all others is at most a part of some total that the source keeps, such as the growth of the reward for one
share times the shares of the user. So only arithmetic about the touched records is left.
-/
namespace Hence.Core.Spec

/-- However many different objects one takes, `f` adds up to at most `n` over them. -/
def AddsAtMost (tys : List Ty) (f : List Nat → Nat) (n : Nat) : Prop :=
  ∀ ks : List (List Nat), ks.Nodup → (∀ k ∈ ks, keysFit tys k) → (ks.map f).sum ≤ n

namespace AddsAtMost
variable {tys : List Ty} {f g u : List Nat → Nat} {n m t : Nat}

theorem more (h : AddsAtMost tys f n) (le : n ≤ m) : AddsAtMost tys f m := fun ks nd real => Nat.le_trans (h ks nd real) le

theorem less (h : AddsAtMost tys f n) (le : ∀ k, keysFit tys k → g k ≤ f k) : AddsAtMost tys g n := fun ks nd real =>
  Nat.le_trans (sum_le_each g f ks fun k m => le k (real k m)) (h ks nd real)

theorem one (h : AddsAtMost tys f n) {k : List Nat} (real : keysFit tys k) : f k ≤ n := by
  simpa using h [k] (by simp) (by simpa using real)

theorem zero (none : ∀ k, keysFit tys k → f k = 0) : AddsAtMost tys f n := fun ks nd real => by
  have := sum_le_each f (fun _ => 0) ks fun k m => Nat.le_of_eq (none k (real k m))
  have z : (ks.map fun _ => 0).sum = 0 := by induction ks <;> simp_all
  omega

/-- What each one gets for their part, rounded down, is together at most what all parts are worth. -/
theorem parts {w : List Nat → Nat} {W : Nat} (total : Adds tys w W) (P Q : Nat) : AddsAtMost tys (fun k => w k * P / Q) (W * P / Q) := by
  intro ks nd real
  by_cases z : Q = 0
  · subst z; simp only [Nat.div_zero]; induction ks <;> simp_all
  refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mpr (Nat.le_trans ?_ (Nat.mul_le_mul_right P (total.le ks nd real)))
  clear nd real
  induction ks with
  | nil => simp
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
theorem parts' {w : List Nat → Nat} {W : Nat} (total : Adds tys w W) (P Q : Nat) : AddsAtMost tys (fun k => P * w k / Q) (W * P / Q) :=
  (parts total P Q).less fun k _ => by rw [Nat.mul_comm]; exact Nat.le_refl _

/-- A call touches the objects `xs`. For every other one `f` grows by at most `u`, and `u` adds up to `t` over all objects. Then the new sum is
    bounded if the numbers fit: `F` is what the others had, and `R` what they get. -/
theorem step (old : AddsAtMost tys f n) (xs : List (List Nat)) (nd : xs.Nodup) (real : ∀ k ∈ xs, keysFit tys k) (total : Adds tys u t)
    (others : ∀ k, keysFit tys k → k ∉ xs → g k ≤ f k + u k)
    (fits : ∀ F R, F + (xs.map f).sum ≤ n → R + (xs.map u).sum ≤ t → F + R + (xs.map g).sum ≤ m) : AddsAtMost tys g m := by
  intro ks ndk realk
  obtain ⟨rest,is⟩ : ∃ r, r = ks.filter (· ∉ xs) := ⟨_,rfl⟩
  have inRest : ∀ k ∈ rest, k ∈ ks ∧ k ∉ xs := fun k m => by simpa [is] using m
  have realRest : ∀ k ∈ rest, keysFit tys k := fun k m => realk k (inRest k m).1
  have both : (xs ++ rest).Nodup := List.nodup_append.mpr ⟨nd,is ▸ ndk.filter _,fun a m b mb e => (inRest b mb).2 (e ▸ m)⟩
  have realBoth : ∀ k ∈ xs ++ rest, keysFit tys k := fun k m => (List.mem_append.mp m).elim (real k) (realRest k)
  have before := old _ both realBoth
  have weight := total.le _ both realBoth
  rw [List.map_append,List.sum_append] at before weight
  have grows := sum_le_each g (fun k => f k + u k) rest fun k m => others k (realRest k m) (inRest k m).2
  rw [sum_plus] at grows
  have now := fits (rest.map f).sum (rest.map u).sum (by omega) (by omega)
  have inside : (ks.map g).sum ≤ (xs.map g).sum + (rest.map g).sum := by
    have : ∀ (ys ks : List (List Nat)), ks.Nodup → ((ks.filter (· ∈ ys)).map g).sum + ((ks.filter (· ∉ ys)).map g).sum = (ks.map g).sum := by
      intro ys ks _
      induction ks with
      | nil => rfl
      | cons k ks ih => have := ih (by simp_all); by_cases h : k ∈ ys <;> simp [h] <;> simp at this <;> omega
    have split := this xs ks ndk
    rw [← is] at split
    have few := sum_split g (ks.filter (· ∈ xs)) xs (ndk.filter _) (fun k m => by simpa using (List.mem_filter.mp m).2) nd
    omega
  omega

end AddsAtMost

/-- **Everybody can be paid at once.** For every finite group of users, what the contract owes them adds up to at most `balance`. So the last one
    who comes gets their part too. -/
def Solvent (owed : Nat → Nat) (balance : Nat) : Prop :=
  ∀ users : List Nat, users.Nodup → (∀ who ∈ users, who < 2^160) → (users.map owed).sum ≤ balance

/-- The proof keeps the debts exact, `d` times as fine, and rounds each of them down only here. -/
theorem AddsAtMost.solvent {f : List Nat → Nat} {owed : Nat → Nat} {balance d : Nat} (h : AddsAtMost [.address] f (d * balance)) (pos : 0 < d)
    (round : ∀ who, owed who * d ≤ f [who]) : Solvent owed balance := by
  intro users nd real
  have all := h (users.map fun u => [u]) (nd.map _ fun a b ne e => ne (by simpa using e)) (by
    intro k m; obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact keysFit_cons (has_below rfl (real u mu)) keysFit_nil)
  have each : ∀ us : List Nat, (us.map owed).sum * d ≤ ((us.map fun u => [u]).map f).sum := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul]; exact Nat.add_le_add (round u) ih
  exact Nat.le_of_mul_le_mul_right (Nat.mul_comm d balance ▸ Nat.le_trans (each users) all) pos

theorem AddsAtMost.solvent' {f : List Nat → Nat} {owed : Nat → Nat} {balance : Nat} (h : AddsAtMost [.address] f balance) (same : ∀ who, owed who ≤ f [who]) :
    Solvent owed balance := AddsAtMost.solvent (d := 1) (by rw [Nat.one_mul]; exact h) (by decide) fun who => by rw [Nat.mul_one]; exact same who

end Hence.Core.Spec
