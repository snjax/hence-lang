import tests.ThreePoolForecast
import Hence.ThreePool.Launch

/-! Constructor-only checks for the linked proof, with no trade witness. -/
namespace Hence.Tests.PoolForecast
open IR.Auto.Batch.ProjectReplay

private def accepted (ds : List CreateInput) : Bool :=
  ThreePool.Launch.check ⟨ds, [], List.replicate ds.length none⟩

#guard accepted creates
#guard accepted (creates.map fun x => if x.index == 0 then {x with target := 12345} else x)
#guard accepted (creates.map fun x => if x.index == 1 then {x with sender := stranger} else x)
#guard accepted ((creates.take 4).reverse ++ creates.drop 4)

#guard !accepted (creates.drop 1)
#guard !accepted (creates.reverse)
#guard !accepted (creates.map fun x => if x.index == 1 then {x with target := 12345} else x)
#guard !accepted (creates.map fun x => if x.index == 2 then {x with limit := 0} else x)
#guard !accepted (creates.map fun x => if x.index == 2 then {x with target := 12345} else x)
#guard !accepted (creates.map fun x => if x.index == 0 then {x with input := []} else x)

private def paid (amount : Nat) :=
  ThreePool.Launch.check ⟨creates, [(user,amount)], List.replicate 5 (some 2)⟩

#guard paid 100000000
#guard !paid 1

end Hence.Tests.PoolForecast
