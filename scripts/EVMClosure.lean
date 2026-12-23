import Lean
import Hence.EVM.Machine
import Hence.EVM.Storage
import Hence.EVM.Deployment
import Hence.EVM.CreateAddress
import Hence.World.Execution
import Hence.World.Creation
import Hence.World.LocalCreate
import Hence.World.Series

/- Run via scripts/check_evm_closure.py. Track references in the elaborated
   types and bodies, including constructors and generated pattern matches.
   Only report the source declarations once, at their name token. -/
open Lean

run_meta do
  let env ← getEnv
  let mut pending := [``Hence.EVM.run, ``Hence.EVM.Storage.run,
    -- The semantics take the hash as an argument. This is the deployed one.
    ``Hence.EVM.Hash.keccak,
    ``Hence.EVM.Deployment.run, ``Hence.EVM.Create.address,
    ``Hence.World.Execution.run, ``Hence.World.Execution.Creation.run,
    ``Hence.World.Execution.LocalCreate.run, ``Hence.World.Execution.series]
  let mut seen : NameSet := {}
  let mut rows : Array Json := #[]
  let mut inputs := false
  repeat
    -- Visit the predicates only after exhausting execution dependencies.
    -- Shared definitions stay in the execution count exactly once.
    if pending.isEmpty && !inputs then
      inputs := true
      pending := [``Hence.EVM.Storage.Env.Valid, ``Hence.EVM.Storage.State.Valid]
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throwError "missing module for {name}"
    let mod := env.header.moduleNames[idx.toNat]!
    if mod.getRoot == `Init then continue
    unless mod.getRoot == `Hence do
      throwError "dependency outside the model and Lean Init: {name} in {mod}"
    let some info := env.find? name | throwError "unknown declaration {name}"
    if info.isTheorem then continue
    -- A definition that fixes the hash would escape theorems about every hash.
    if name != ``Hence.EVM.Hash.keccak &&
        info.getUsedConstantsAsSet.contains ``Hence.EVM.Hash.keccak then
      throwError "{name} fixes the hash instead of taking it as an argument"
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
