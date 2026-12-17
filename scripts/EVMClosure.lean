import Lean
import FormalEVM.EVM.Machine
import FormalEVM.EVM.Storage
import FormalEVM.EVM.Deployment
import FormalEVM.EVM.CreateAddress
import FormalEVM.World.Execution
import FormalEVM.World.Creation
import FormalEVM.World.LocalCreate
import FormalEVM.World.Series

/- Run via scripts/check_evm_closure.py. Track references in the elaborated
   types and bodies, including constructors and generated pattern matches.
   Only report the source declarations once, at their name token. -/
open Lean

run_meta do
  let env ← getEnv
  let mut pending := [``FormalEVM.EVM.run, ``FormalEVM.EVM.Storage.run,
    ``FormalEVM.EVM.Deployment.run, ``FormalEVM.EVM.Create.address,
    ``FormalEVM.World.Execution.run, ``FormalEVM.World.Execution.Creation.run,
    ``FormalEVM.World.Execution.LocalCreate.run, ``FormalEVM.World.Execution.series]
  let mut seen : NameSet := {}
  let mut rows : Array Json := #[]
  let mut inputs := false
  repeat
    -- Visit the predicates only after exhausting execution dependencies.
    -- Shared definitions stay in the execution count exactly once.
    if pending.isEmpty && !inputs then
      inputs := true
      pending := [``FormalEVM.EVM.Storage.Env.Valid, ``FormalEVM.EVM.Storage.State.Valid]
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throwError "missing module for {name}"
    let mod := env.header.moduleNames[idx.toNat]!
    if mod.getRoot == `Init then continue
    unless mod.getRoot == `FormalEVM do
      throwError "dependency outside the model and Lean Init: {name} in {mod}"
    let some info := env.find? name | throwError "unknown declaration {name}"
    if info.isTheorem then continue
    pending := info.getUsedConstantsAsSet.toList ++ pending
    if info.isCtor || (info matches .recInfo _) || env.isProjectionFn name ||
        isAuxRecursor env name then
      continue
    let some ranges ← findDeclarationRanges? name | do
      -- Structural recursion introduces a worker named _f without its own source.
      if Meta.isMatcherCore env name || isSparseCasesOn env name ||
          (isCtorIdxCore? env name).isSome || (name matches .str _ "_f") then continue
      throwError "no source location for {name} in {mod}"
    rows := rows.push <| Json.mkObj [
      ("module", toJson mod.toString), ("line", toJson ranges.selectionRange.pos.line),
      ("inputsOnly", toJson inputs),
      ("declaration", toJson (privateToUserName name).toString)]
  IO.println (toJson rows).compress
