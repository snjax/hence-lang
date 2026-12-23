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

private def params (body : String) :=
  (ProductRate.parameters (chargeSource (formula body))).toOption

#guard params "a * b / 10" == some (10,0)
#guard params "(a * b + 0) / 1" == some (1,0)
#guard params "(a * b + 1) / 1" == none
#guard params "(b * a + 0) / 10" == some (10,0)
#guard params "(5 + b * a) / 10" == some (10,5)
#guard params "(a * b + (10 - 1)) / (5 * 2)" == some (10,9)
#guard params "(a * b + 10) / 10" == none
#guard params "(a * b + 11) / 10" == none
#guard params "(a * b + (3 - 4)) / 10" == none
#guard params "(a * b + a) / 10" == none
#guard params "(a * b + 1) / 0" == none
#guard params "a * (b + 1) / 10" == none
#guard params "a * b / 10 + 1" == none
#guard params "(a * b + 10 - 1) / 10" == none

private def rounded :=
  chargeSource ((include_str "../examples/historical/ThreePoolCeil.hence").toUTF8.data.toList.map UInt8.toNat)
private def d : Nat := 20000000000
private def fee := ProductRate.eval d (d-1)
example : ProductRate.Realizes rounded d fee :=
  ProductRate.realizes (d-1) (by decide +kernel) (fun _ _ => rfl)
example : ProductRate.Realizes (chargeSource (formula "(5 + b * a) / 10")) 10 (ProductRate.eval 10 5) :=
  ProductRate.realizes 5 (by decide +kernel) (fun _ _ => rfl)
example : ProductRate.Realizes (chargeSource (formula "(a * b + 0) / 10")) 10 (ProductRate.eval 10 0) :=
  ProductRate.realizes 0 (by decide +kernel) (fun _ _ => rfl)

#guard [0,1,4999,5000,5001].map (fun a => fee a 4000000) == [some 0,some 1,some 1,some 1,some 2]
#guard fee (2^256-1) 0 == some 0
#guard fee (2^256-d) 1 == some ((2^256-1) / d)
#guard fee (2^256-d+1) 1 == none
#guard fee (2^255) 2 == none
#guard [4,5,6].map (fun n => ProductRate.eval 10 5 n 1) == [some 0,some 1,some 1]
#guard ProductRate.eval d 0 (2^256-1) 1 == some ((2^256-1) / d)

-- The actual receipt also binds the model selected at elaboration.
example : ProductRate.Realizes (chargeSource ruleBytes) feeDenominator charge :=
  ProductRate.realizes feeBias (by decide +kernel) (fun _ _ => rfl)

#guard charge (2^255) 2 == none
#guard charge (2^255) 1 == ProductRate.eval feeDenominator feeBias (2^255) 1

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
