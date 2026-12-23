import Hence.ThreePool.ReadSupply

namespace TestReadSupply
open Hence IR.Auto IR.Auto.Batch DSL.ThreePool DSL.Fixed
open ThreePool.ReadForecast

variable {token : World.Address} {s : DSL.State} (valid : DSL.CurveLP.Valid s)

example (i : ServiceReplay.Request) {q : Request} (v : q.method.view = true)
    (target : q.target = token.val) (header : q.method = Assets.totalSupply)
    (accepted : q.method.accepts q.args = true) :
    ∃ a, (shareReader token s valid i).read q v = some a :=
  supply valid v target header accepted

private def ledger := DSL.CurveLP.initial 25 [] [] 2 7
private theorem live : DSL.CurveLP.Valid ledger :=
  DSL.CurveLP.Valid.initial (by decide) (by decide) (by decide) (by decide) (by decide)

-- Keep an oracle miss (none) distinct from a refusal (some none).
private def read (q : Request) (v : q.method.view = true) : Option (Option Nat) := do
  match ← (Timed.Calls.ReadForecast.leaf (σ:=Pool) ThreePool.MoveForecast.shares
    30 25 ledger live).read q v with
  | .word n _ => return some n
  | .refused _ => return none

example : read ⟨30,Assets.totalSupply,[]⟩ rfl = some (some 700) := by decide +kernel
example : read ⟨31,Assets.totalSupply,[]⟩ rfl = none := by decide +kernel
example : read ⟨30,Assets.totalSupply,[1]⟩ rfl = none := by decide +kernel
example : read ⟨30,Assets.balanceOf,[25]⟩ rfl = none := by decide +kernel

#print axioms Hence.ThreePool.ReadForecast.supply
end TestReadSupply
