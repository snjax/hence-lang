import FormalEVM.DSL.Fixed.Bounds
import FormalEVM.DSL.Fixed.Syntax

namespace FormalEVM.DSL.Fixed

/-- A read-only ABI call with exactly one uint256 result. The legacy
    three-argument form declares every argument as address. -/
def readWord (target : Nat) (method : String) (args : List Nat)
    (fields : List Field := args.map (fun _ => .scalar .address)) : Flow Nat :=
  let header : Header := ⟨method, fields, [.scalar .uint], true⟩
  .call ⟨target,header,args⟩ fun
    | .returned [x] => if x < 2^256 then .done x else .fail
    | _ => .fail

/-- Declare the external ABI in argument order, including repeated values.
    Example: readTypedWord s.oracle "quote" [amount : uint256, msg.sender : address]. -/
scoped syntax "readTypedWord " term:max term:max "[" (term ":" wireTy),* "]" : term

macro_rules
  | `(readTypedWord $target $name [$[$xs:term : $ts:wireTy],*]) => do
    let fields ← ts.mapM abiField
    `(readWord $target $name [$xs,*] [$fields,*])

theorem readWord.bound {target : Nat} {method : String} {args : List Nat} {fields : List Field} :
    Flow.All InWord (readWord target method args fields) := by
  simp only [readWord, Flow.All]
  rintro (_ | _ | _ | ⟨x, _ | _⟩) <;> simp [Flow.All] <;> split <;> simp_all [Flow.All, InWord]

end FormalEVM.DSL.Fixed
