import FormalEVM.IR.Checked.Update.Front

/-! Kernel regression checks for necessary conditions inferred from user
    source before a checked update reads storage. -/
open FormalEVM FormalEVM.IR.Checked.Update.Filter
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def guards (body : String) (viewOnly := true) : Option (List Guard) :=
  let access := if viewOnly then "view " else ""
  let source := "contract Meter { state x: Nat external " ++ access ++
    "checked quote(a: Nat, b: Nat) { " ++ body ++ " } }"
  (DSL.Source.CheckedUpdate.parse (source.toUTF8.data.toList.map UInt8.toNat)).toOption.map active

-- The two spellings are identical after substitution. Repeated checks
-- must incur one test even when the value also occurs in the return.
example : guards "let n = 8 * a return n + a * 8" = some [.bits 0 253] := by decide +kernel
example : guards "require a != b return a * 8" =
    some [.different 0 1, .bits 0 253] := by decide +kernel
example : guards "x = b * 9 return x" false = some [.bits 1 253] := by decide +kernel
example : guards "return b * x + a * 1" = some [] := by decide +kernel

-- Input positions must survive timestamp insertion and stage boundaries.
-- Results from a solver have no assumed relation to an original argument.
example : guards "let seed = x + block.timestamp let s = iterate(seed, 7, seed / 2)
    let y = iterate(s, 3, s / 3) return 8 * y + b * 2" = some [.bits 1 255] := by decide +kernel

-- A bound derived from a minimum rate is necessary only. At a larger
-- rate another value passing the filter can still overflow in the body.
example : Guard.accepts [2^253-1] (.bits 0 253) = true := by decide +kernel
example : Guard.accepts [2^253] (.bits 0 253) = false := by decide +kernel
