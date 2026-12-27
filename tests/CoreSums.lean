import Hence.Core.Refute.Unkept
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

/-- Over all numbers the same summand gives 12: a sum counts what its own keys say. -/
example : Adds [.word 256] (odd "units") 12 := by
  refine Adds.of (tys := [.word 256]) (f := odd "units") [[1],[2^160]] (by simp) (by simp [keysFit,Ty.has,Ty.bound]) fun k _ nz => ?_
  by_cases a : k = [1]
  · simp [a]
  · by_cases b : k = [2^160]
    · simp [b]
    · exact absurd (by simp [odd,a,b]) nz

/-- A specification with one table and one rule. -/
def ruled (rule : Rule) : Core.Spec where
  name := "Some"
  tables := [{name := "units", keys := [.address], value := .word 256}]
  invariants := [{rule}]
  events := []
  errors := []
  creation := {name := "constructor", body := .stop}
  methods := []

/-- `sum(units)` with other objects than those of the table is not well formed. -/
def summing (keys : List Ty) : Core.Spec := ruled (.whole "units" keys (.lit 0))

example : (summing [.address]).formed = true := by decide +kernel
example : (summing [.word 256]).formed = false := by decide +kernel
example : (summing []).formed = false := by decide +kernel

/-- A key is a word. -/
example : (summing [.uint]).formed = false := by decide +kernel
/-- A sum over a whole table names a table of the source, with exactly its keys. -/
example : (ruled (.whole "debts" [.address] (.lit 0))).formed = false := by decide +kernel
example : (summing [.address, .address]).formed = false := by decide +kernel
example : ({summing [.address] with tables := [{name := "units", keys := [.uint], value := .word 256}], invariants := []} : Core.Spec).formed = false := by
  decide +kernel

/-- With a summand of its own a sum names its keys itself. Each of them has to be a word, those in front of the sum too. -/
def adding (outer keys : List Ty) : Core.Spec := ruled (.sum outer keys (.op .mul (.read "units" [.var 0]) (.lit 2)) (.lit 0))

example : (adding [] [.address]).formed = true := by decide +kernel
example : (adding [.address] [.word 256]).formed = true := by decide +kernel
example : (adding [] [.uint]).formed = false := by decide +kernel
example : (adding [.uint] [.address]).formed = false := by decide +kernel

end Hence.Core.Spec

namespace Hence.Core.Spec

private def byAsset := Rule.sum [.word 256] [.address]
  (.read "owed" [.var 0, .var 1]) (.read "Reserve.outstanding" [.var 0])

private def book (first second : Nat) : Store :=
  [(("owed", [2, 7]), 5), (("owed", [2, 8]), 3), (("owed", [3, 7]), 4),
   (("owed", [3, 2^160]), 10), (("owed", [2, 7]), 99),
   (("Reserve.outstanding", [2]), first), (("Reserve.outstanding", [3]), second)]

-- Swapping the totals keeps the global sum. A shadowed entry and an invalid address do not count.
#guard byAsset.check []
#guard byAsset.check (book 8 4)
#guard !Refute.fails (book 8 4) byAsset
#guard !byAsset.check (book 4 8)
#guard Refute.fails (book 4 8) byAsset
#guard !byAsset.check [(("Reserve.outstanding", [3]), 1)]

-- A nonzero contribution at absent addresses cannot be discarded.
private def unknownTail := Rule.sum [] [.address] (.lit 1) (.lit 0)
#guard !unknownTail.check []
#guard !Refute.fails [] unknownTail
#guard (Rule.sum [] [] (.lit 9) (.lit 9)).check []
#guard (Rule.sum [.address] [.address, .address]
  (.read "parts" [.var 0, .var 1, .var 2]) (.read "book" [.var 0])).check
    [(("parts", [1,1,1]), 4), (("book", [1]), 4)]

end Hence.Core.Spec
