import Hence.Core.Theory.Relation
import Hence.Core.Spec.Sum

/-!
What a group of accounts holds in a table with one key. An attacker can have many
addresses, so a theorem about what somebody can gain speaks about a group.
-/
namespace Hence.Core.Spec

/-- The sum of what the accounts have. -/
def holding (G : List Nat) (f : Nat → Nat) : Nat := (G.map f).sum

theorem holding_same {G : List Nat} {f g : Nat → Nat} (h : ∀ k, g k = f k) : holding G g = holding G f := by
  rw [funext h]

theorem holding_out {G : List Nat} {f g : Nat → Nat} {x : Nat} (o : x ∉ G) (h : ∀ k, k ≠ x → g k = f k) : holding G g = holding G f :=
  congrArg List.sum (List.map_congr_left fun k m => h k fun e => o (e ▸ m))

/-- One account changes, so the group changes by as much. -/
theorem holding_one {f g : Nat → Nat} {x : Nat} (h : ∀ k, k ≠ x → g k = f k) :
    ∀ {G : List Nat}, G.Nodup → x ∈ G → holding G g + f x = holding G f + g x
  | [], _, m => by cases m
  | y :: G, nd, m => by
    have ⟨no, nd⟩ := List.nodup_cons.mp nd
    simp only [holding, List.map_cons, List.sum_cons]
    by_cases e : x = y
    · subst e
      have := holding_out (G := G) no h
      simp only [holding] at this; omega
    · have := holding_one h nd ((List.mem_cons.mp m).resolve_left e)
      have := h y (Ne.symm e)
      simp only [holding] at *; omega

/-- A group holds at most the whole. -/
theorem holding_le {G : List Nat} {f : Nat → Nat} {n : Nat} (nd : G.Nodup) (real : ∀ k ∈ G, k < 2^160)
    (h : Adds [Ty.address] (fun ks => f (ks.headD 0)) n) : holding G f ≤ n := by
  have := h.le (G.map fun k => [k]) (List.pairwise_map.mpr (nd.imp fun ne e => ne (List.cons.inj e).1)) (by
    intro ks m
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
    exact keysFit_cons (has_below rfl (real k mk)) keysFit_nil)
  simpa [holding, Function.comp_def] using this

theorem nodup_eraseDups : ∀ G : List Nat, G.eraseDups.Nodup
  | [] => by simp
  | a :: G => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by G => G.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end Hence.Core.Spec
