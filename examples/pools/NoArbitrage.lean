import Hence.DSL.Examples.StableTriangle

open Hence.DSL Hence.DSL.Examples.Stable

namespace Hence.Examples.NoArbitrage

-- Token identifiers in the Stable specification. All amounts are in base units.
abbrev A := 30
abbrev B := 40
abbrev C := 50

-- Quantify over every finite sequence of calls, across all traders.
theorem roundTrip {s t : State} {log : List Effect}
    (run : Journal s log t)
    (seeded : 0 < s (.scalar "shares"))
    (traded : log ≠ [])
    (repayB : sent log B ≤ received log B)
    (repayC : sent log C ≤ received log C) :
    received log A + 1 ≤ sent log A :=
  run.lossA seeded traded repayB repayC

-- Check that the premises hold for a real path through the model.
open Triangle in
theorem route :
    Journal initial trace final ∧
    sent trace A = 10^19 ∧ received trace A = 9988004194104307008 ∧
    sent trace B = 9995995 ∧ sent trace B = received trace B ∧
    sent trace C = 9991996 ∧ sent trace C = received trace C ∧
    received trace A + 1 ≤ sent trace A :=
  ⟨cycle, loss.1, by decide +kernel, by decide +kernel, loss.2.1,
    by decide +kernel, loss.2.2.1,
    roundTrip cycle (by decide +kernel) (by decide +kernel) (Nat.le_of_eq loss.2.1) (Nat.le_of_eq loss.2.2.1)⟩

#print axioms roundTrip
#print axioms route

open Triangle in
#eval IO.println s!"A sent {sent trace A}, A received {received trace A} (base units)"

end Hence.Examples.NoArbitrage
