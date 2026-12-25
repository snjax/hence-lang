import Hence.Core.Spec.Sum
import Hence.Core.Spec.Check

/-! A sum counts the objects of its table and nothing else. -/
namespace Hence.Core.Spec

/-- An account with 5, and an entry of 7 at a number that is no address. -/
def odd : State := fun _ ks => if ks = [1] then 5 else if ks = [2^160] then 7 else 0

example : Total odd "units" [.address] 5 := by
  refine Adds.of (f := odd "units") [[1]] (by simp) (by simp [keysFit,Ty.has,Ty.bound]) fun k real nz => ?_
  have : k = [1] ∨ k = [2^160] := by
    by_cases a : k = [1]
    · exact .inl a
    · by_cases b : k = [2^160]
      · exact .inr b
      · exact absurd (by simp [odd,a,b]) nz
  rcases this with rfl | rfl
  · simp
  · exact absurd real.1 (by decide)

/-- There is only one sum, so 12 is none. -/
example (h : Total odd "units" [.address] 5) : ¬ Total odd "units" [.address] 12 := fun other => by cases h.adds.unique other

/-- A specification whose sum is over other objects than those of the table is not well formed. -/
def summing (keys : List Ty) : Core.Spec where
  name := "Some"
  tables := [{name := "units", keys := [.address], value := .word 256}]
  invariants := [{rule := .sum "units" keys (.lit 0)}]
  events := []
  errors := []
  creation := {name := "constructor", body := .stop}
  methods := []

example : (summing [.address]).formed = true := by decide +kernel
example : (summing [.word 256]).formed = false := by decide +kernel
example : (summing []).formed = false := by decide +kernel

/-- A key is a word. -/
example : (summing [.uint]).formed = false := by decide +kernel
example : ({summing [.address] with tables := [{name := "units", keys := [.uint], value := .word 256}], invariants := []} : Core.Spec).formed = false := by
  decide +kernel

end Hence.Core.Spec
