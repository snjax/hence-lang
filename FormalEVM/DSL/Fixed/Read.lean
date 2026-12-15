import FormalEVM.DSL.Fixed.Bounds

namespace FormalEVM.DSL.Fixed

/-- A read-only ABI call with address arguments and exactly one uint256 result.
    No assertion is made about the value supplied by the external address. -/
def readWord (target : Nat) (method : String) (args : List Nat) : Flow Nat :=
  let header : Header :=
    ⟨method, args.map (fun _ => .scalar .address), [.scalar .uint], true⟩
  .call ⟨target,header,args⟩ fun
    | .returned [x] => if x < 2^256 then .done x else .fail
    | _ => .fail

theorem readWord.bound {target : Nat} {method : String} {args : List Nat} :
    Flow.All InWord (readWord target method args) := by
  simp only [readWord, Flow.All]
  rintro (_ | _ | _ | ⟨x, _ | _⟩) <;> simp [Flow.All] <;> split <;> simp_all [Flow.All, InWord]

end FormalEVM.DSL.Fixed
