import FormalEVM.DSL.Examples.V1Total

namespace FormalEVM.DSL.Examples.V1

def product (s : State) := s (.scalar "reserveA") * s (.scalar "reserveB")

structure Progress (s t : State) : Prop where
  reserves : product s ≤ product t
  rights : 0 < s (.scalar "shares") →
    t (.scalar "shares") = s (.scalar "shares") ∧
    ∀ owner, t (.field "units" owner) = s (.field "units" owner)

variable {s t u : State}

theorem Progress.refl (s : State) : Progress s s := ⟨Nat.le_refl _,fun _ => ⟨rfl,fun _ => rfl⟩⟩

theorem Progress.trans (a : Progress s t) (b : Progress t u) : Progress s u := by
  refine ⟨Nat.le_trans a.reserves b.reserves,fun pos => ?_⟩
  obtain ⟨total,h⟩ := a.rights pos
  obtain ⟨total',h'⟩ := b.rights (total.symm ▸ pos)
  exact ⟨total'.trans total,fun i => (h' i).trans (h i)⟩

theorem Movement.progress {p : Plan} (h : Movement s p t) : Progress s t := by
  cases h with
  | unchanged => exact .refl _
  | seed => exact ⟨Nat.zero_le _, fun impossible => False.elim (Nat.lt_irrefl 0 impossible)⟩
  | @trade s sender dx dy result d _ _ _ _ _ fits fair =>
    refine ⟨?_,?_⟩
    · have grow := fair.product (Nat.le_of_lt fits)
      rw [←d.reserveIn,←d.reserveOut] at grow
      cases d
      · exact grow
      · simpa only [product,Direction.input,Direction.output,Nat.mul_comm] using grow
    · cases d <;> simp [Direction.update,Direction.input,Direction.output,credit,replace]

theorem progress {name : String} {c : Context} {rs : List Reply} {out : Outcome}
    (pre : Valid c.read) (h : V1.admits name c rs out t) : Progress c.read t := by
  cases c
  obtain ⟨_,_,move⟩ := movement pre h
  exact move.progress

end FormalEVM.DSL.Examples.V1
