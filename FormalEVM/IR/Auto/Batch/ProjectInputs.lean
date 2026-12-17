import FormalEVM.IR.Auto.Batch.ProjectReplay

/-! Build the creation prefix from input data. No post-state, gas usage, logs,
    or returned code are supplied by the caller. ProjectReplay.checkUsing still
    checks address occupancy and executes the whole prefix in order. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution

structure CreateInput where
  index : Nat
  sender : Address
  target : Address
  input : Bytes
  limit : Nat
  now : Fin EVM.modulus
  access : EVM.Deployment.AccessList := []

def CreateInput.receipt (images : Images) (d : CreateInput) : Option Transaction := do
  guard (Access.valid d.access)
  let (boot, image) ← images[d.index]?
  let .created code post gas := Creation.run (boot ++ d.input)
      ⟨d.now, d.sender, d.target, 0, d.limit, d.access⟩ | none
  if image.isEmpty || code != image then none else
    return ⟨some d.index, d.sender, d.target, d.input, d.limit, gas, d.now,
      .returned code, post.logs, [], d.access, []⟩

def materialize (images : Images) (ds : List CreateInput) : Option (List Transaction) :=
  if ds.any fun d => Calls.precompile d.target || ds.any (·.sender == d.target) then none
  else ds.mapM (CreateInput.receipt images)

end FormalEVM.IR.Auto.Batch.ProjectReplay
