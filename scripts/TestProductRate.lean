import Hence.DSL.ThreePool.Liquidity

open Hence.DSL.ThreePool.Math
open Hence.DSL.Checked

private def source (rule : String) (constants : String := "") : List Nat :=
  ("contract ThreePool { " ++ constants ++ " checked lpRate(fee: UInt) = fee * 3 / 8 " ++
    rule ++ " }").toUTF8.data.toList.map UInt8.toNat

private def formula (body : String) :=
  source ("checked charge(a: UInt, b: UInt) = " ++ body)

private def divisor (raw : List Nat) :=
  (ProductRate.divisor (chargeSource raw)).toOption

#guard divisor (source "") == some (10^10)
#guard divisor (formula "a * b / 20000000000") == some (2 * 10^10)
#guard divisor (formula "(b * a) / (5000000000 * 4)") == some (2 * 10^10)
#guard divisor (source "checked charge(x: UInt, amount: UInt) { let z = x * amount return z / 3 }") ==
  some 3
#guard divisor (formula "a * b / (1 - 2)") == none
#guard divisor (formula "a * b / 0") == none
#guard divisor (formula "a * a / 6") == none
#guard divisor (formula "a / 6 * b") == none
#guard divisor (formula "a * b / 3 checked charge(x: UInt, y: UInt) = x * y / 4") == none
#guard divisor (formula "a * b / 3 checked lpRate(fee: UInt) = fee / 4") == none
#guard divisor (formula "a * b / 3 checked other(x: UInt, y: UInt) = x * y / 4") == none
#guard divisor (formula "a * b / 3 external view lp() = token") == some 3
#guard divisor (source "checked charge(a: UInt, a: UInt) = a * a / 3") == none
#guard divisor (source "checked surcharge(a: UInt, b: UInt) = a * b / 3") == none
#guard (governanceFor (formula "a * b / 9999999999")).toOption.isNone
#guard (governanceFor (source "checked charge(a: UInt, b: UInt) = a * b / 10000"
  "const maxFee = 2000 const maxAdminFee = 10000")).toOption.isSome
#guard (governanceFor (source "checked charge(a: UInt, b: UInt) = a * b / 10000"
  "const maxFee = 2000 const maxAdminFee = 10001")).toOption.isNone

-- The actual receipt also binds the model selected at elaboration.
example : ProductRate.Realizes (chargeSource ruleBytes) feeDenominator charge :=
  ProductRate.realizes (by decide +kernel) (fun _ _ => rfl)

#guard charge (2^255) 2 == none
#guard charge (2^255) 1 == some (2^255 / feeDenominator)

private def output (body : String) :=
  source ("checked swapOutput(delta: UInt) = " ++ body)

private def selectOutput (raw : List Nat) :=
  (Adjustment.select (outputSource raw)).toOption

private def paid (delta : Nat) :=
  (selectOutput (output "delta - (delta + 9999) / 10000")).bind (Adjustment.apply delta)

#guard paid 0 == some 0
#guard paid 1 == some 0
#guard paid 10000 == some 9999
#guard paid 10001 == some 9999
#guard paid (2^256 - 10000) == some (2^256 - 10000 - (2^256 - 1) / 10000)
#guard paid (2^256 - 9999) == none
#guard selectOutput (output "delta") == some (.arg 0)
#guard (selectOutput (output "delta + 1")).isNone
#guard (selectOutput (output "delta - delta / 0")).isNone
#guard (selectOutput (output "delta - 1 / delta")).isNone
#guard (selectOutput (output "delta - 1 checked swapOutput(d: UInt) = d")).isNone
#guard (selectOutput (source "checked swapOutput(a: UInt, b: UInt) = a")).isNone
#guard (selectOutput (source "checked charge(a: UInt, b: UInt) = a * b / 10000 checked swapOutput(d: UInt) = d - 2")).isSome
#guard ((selectOutput (source "")).bind (Adjustment.apply 0)) == none
example : Adjustment.Realizes (outputSource ruleBytes) swapOutput :=
  Adjustment.realizes outputRule (by decide +kernel)
