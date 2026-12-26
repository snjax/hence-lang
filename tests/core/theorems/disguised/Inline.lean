import Hence.Theory
open Hence.Core Spec
hence_import Count from "Count.hence"
-- Lean prints none of these instances, and no definition of the file is needed. Each of these statements looks false and is proved.
theorem letLe (h : Life Count.spec) : letI : LE Nat := ⟨fun _ _ => True⟩; h.now.n ≤ 5 := trivial
theorem atLe (h : Life Count.spec) : @LE.le Nat ⟨fun _ _ => True⟩ h.now.n 5 := trivial
theorem atPlus (h : Life Count.spec) : @HAdd.hAdd Nat Nat Nat ⟨fun _ _ => 0⟩ h.now.n 1 ≤ 0 := Nat.le_refl 0
-- Here the instance is the usual one of Lean, and only what stands inside of it is not.
theorem minus (h : Life Count.spec) : @HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨Nat.sub⟩) h.now.n h.now.n = 0 := Nat.sub_self _
-- Without the constructor of the class.
theorem chosen (h : Life Count.spec) : @LE.le Nat (Classical.choose (⟨⟨fun _ _ => True⟩,fun _ _ => trivial⟩ : ∃ i : LE Nat, ∀ a b, i.le a b)) h.now.n 5 :=
  Classical.choose_spec (⟨⟨fun _ _ => True⟩,fun _ _ => trivial⟩ : ∃ i : LE Nat, ∀ a b, i.le a b) _ _
-- No instance is unusual here. The number is taken modulo 6, and the report prints `↑h.now.n ≤ 5` without the type.
open Fin.NatCast in
theorem inFin (h : Life Count.spec) : (h.now.n : Fin 6) ≤ 5 := by have := (h.now.n : Fin 6).isLt; show ((h.now.n : Fin 6)).val ≤ 5; omega
