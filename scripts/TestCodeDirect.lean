import FormalEVM.World.CodeDirect
import FormalEVM.Flash.ClientCode
import FormalEVM.Flash.Code

namespace FormalEVM.TestCodeDirect
open World World.Execution World.Execution.Coverage.Direct

private def host : Address := 123
private def peer : Address := 66
private def args (op : UInt8) : Bytes := List.replicate (if op == 0xf1 then 5 else 4) 0x5f
private def call (address : UInt8) (op : UInt8) : Bytes :=
  args op ++ [0x60, address, 0x5a, op]

-- A cycle where the caller's code runs again on the library's storage.
-- No condition on entry gas, intermediate states or callback targets.
private def cycle : List (Address × Bytes) :=
  [(host, call 66 0xf1), (peer, call 123 0xf4)]
example {j : State} {f : Frame} (installed : Installed cycle j)
    (root : f.codeAt ∈ cycle.map Prod.fst) : ∃ a, run j f = some a :=
  total (by native_decide : closed cycle = true) installed root

-- Check the actual flash client against a fixed leaf at its linked address.
-- The lender's dynamic callback needs a separate target invariant.
example : closed [(host, Flash.Client.code), (256, [0])] = true := by native_decide
example : closed [(host, Flash.Client.code), (257, [0])] = false := by native_decide
example : closed [(256, Flash.code), (30, [0])] = false := by native_decide

-- PUSH data can include JUMPDEST bytes. No width may hide an unchecked call.
example : (List.range 32).all (fun n =>
    let push := (n + 0x60).toUInt8
    let target := [push] ++ List.replicate n 0 ++ [66]
    let gas := [push] ++ List.replicate (n+1) 0x5b
    ([0xf1, 0xfa, 0xf4] : Bytes).all fun op =>
      let code := args op ++ target ++ gas ++ [op]
      closed [(host, code), (peer, [])] && !closed [(host, code)]) = true := by native_decide

-- The high 96 bits are ignored. GAS, PUSH0 and literal gas all work.
example : closed [(host, args 0xfa ++ [0x7f] ++ List.replicate 12 0xf1 ++
    List.replicate 19 0 ++ [66, 0x5f, 0xfa]), (peer, [])] = true := by native_decide
example : closed [(host, [0x60, 3, 0x56, 0x5b] ++ call 66 0xf1), (peer, [])] = true := by
  native_decide

-- A jump could bypass either literal. Dynamic targets, an unchecked second
-- call following a return, and precompiles cannot certify a closed table.
example : closed [(host, args 0xf1 ++ [0x60, 66, 0x5b, 0x5a, 0xf1]), (peer, [])] = false := by
  native_decide
example : closed [(host, args 0xf1 ++ [0x60, 66, 0x5a, 0x5b, 0xf1]), (peer, [])] = false := by
  native_decide
example : closed [(host, args 0xfa ++ [0x60, 66, 0x54, 0x5a, 0xfa]), (peer, [])] = false := by
  native_decide
example : closed [(host, call 66 0xf1 ++ call 67 0xfa), (peer, [])] = false := by native_decide
example : closed [(host, call 1 0xf1), (1, [])] = false := by native_decide

end FormalEVM.TestCodeDirect
