import FormalEVM.IR.Auto.Batch.Roles
import FormalEVM.DSL.Core

namespace FormalEVM.DSL.Fixed

/-- Only encode types supported by both DSLs. A dynamic or narrow type
cannot pass by being silently interpreted as an unsigned 256-bit word. -/
def scalarField : Ty → Option Field
  | .uint => some (.scalar .uint)
  | .bool => some (.scalar .bool)
  | .address => some (.scalar .address)
  | _ => none

def staticHeader (s : Signature) : Option Header := do
  let args ← s.inputs.mapM scalarField
  let outputs ← match s.output with
    | .unit => pure []
    | ty => do pure [← scalarField ty]
  return ⟨s.name, args, outputs, s.mutability != .nonpayable⟩

/-- Check the declaration chosen at each call site, including return data
and whether the call may write state. Dispatch support is checked separately. -/
def exportsAll (provider : DSL.Interface) (calls : List Header) : Bool :=
  calls.all fun h => provider.functions.any fun s => staticHeader s == some h

end FormalEVM.DSL.Fixed
