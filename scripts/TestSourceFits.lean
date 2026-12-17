import FormalEVM.DSL.Exchange.Actions
import FormalEVM.DSL.Semantics
import FormalEVM.DSL.Syntax

namespace TestSourceFits
open FormalEVM.DSL

private def raw (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def actions := include_str "../examples/historical/ExchangeActions.fem"
private def compact :=
  let a := actions.replace "msg.value * reserve < 2^256 && msg.value * shares < 2^256"
    "fits(uint256, msg.value * reserve, msg.value * shares)"
  let a := a.replace "amount * self.balance < 2^256 && amount * reserve < 2^256"
    "fits(uint256, amount * self.balance, amount * reserve)"
  a.replace "shares + minted < 2^256" "fits(uint256, shares + minted)"

-- Compare the complete linked program, including payments, branch order and call indices.
private def linked (source : String) :=
  (Service.parse (raw source) Exchange.Full.imports).toOption

#guard !compact.contains "2^256" && compact != actions
#guard match linked actions with
  | some p => linked compact == some p &&
      (linked (compact.replace "uint256" "uint248")).any (· != p)
  | none => false

private def parse (guard : String) := (Source.parse (raw (
  "contract Batch {
    formula sum(a: Nat, b: Nat) = a + b
    error Large(Nat)
    external check(x: Nat, y: Nat) {
      require " ++ guard ++ "
      return x
    }
  }"))).toOption

private def same (before after : String) : Bool :=
  (parse before).any fun p => parse after == some p

-- Keep operand order, arithmetic and any preceding or subsequent guards intact.
#guard same "x > 0 && x < 2^16 && sum(x, y) * 2 < 2^16 && (x - y) < 2^16 && y > 0"
  "x > 0 && fits(uint16, x, sum(x, y) * 2, (x - y)) && y > 0"
#guard same "x < 256 else Large(x)" "fits(uint8, x) else Large(x)"
#guard (List.range' 1 32).all fun i =>
  same s!"x < 2^{8*i}" s!"fits(uint{8*i}, x)"

-- One typed error applies to the entire conjunction. The first failed
-- requirement must exit without evaluating a later partial expression.
private def outcome (guard : String) (x y : Nat) := do
  let p ← parse guard
  let method ← p.contract.method "check"
  return (← method.execute {args := [x,y]}).result

#guard outcome "x > 0 && 100 / x > 0 else Large(x)" 0 1 == some (.failure (.typed "Large" [0]))
#guard outcome "x > 0 && 100 / x > 0 else Large(x)" 101 1 == some (.failure (.typed "Large" [101]))
#guard same "x < 256 else Large(x) require y < 256 else Large(x)" "fits(uint8, x, y) else Large(x)"
#guard outcome "fits(uint8, x, y) else Large(x)" 256 0 == some (.failure (.typed "Large" [256]))
#guard outcome "fits(uint8, x, y) else Large(x)" 255 256 == some (.failure (.typed "Large" [255]))
#guard outcome "fits(uint8, x, y) else Large(x)" 255 255 == some (.success 255)

private def many (n : Nat) := parse ("fits(uint32, " ++
  String.intercalate ", " (List.replicate n "x") ++ ")")
#guard (many 16).isSome && (many 17).isNone

#guard ["fits()", "fits(uint256)", "fits(uint256,)", "fits(uint256,x,)",
    "fits(uint, x)", "fits(uint0, x)", "fits(uint7, x)", "fits(uint08, x)",
    "fits(uint255, x)", "fits(uint264, x)", "fits(address, x)", "fits(Nat, x)",
    "fits(uint160, msg.sender)", "fits(uint8, x, true)", "fits(uint8, uint8(1))",
    "fits(uint8, x, y) else Large(msg.sender)"].all fun s => (parse s).isNone

-- The shorthand must not reinterpret existing user-defined calls.
#guard (Source.parse (raw "contract Test {
  formula fits(a: Nat, b: Nat) = a + b
  external check(x: Nat) { require fits(x, 1) < 10 return x }
}")).toOption.isSome

open scoped FormalEVM.DSL.Syntax

contract Guarded {
  error Large(Nat)
  external check(x: Nat, y: Nat) {
    require x > 0 && fits(uint8, x, 100 / x, y) else Large(x)
    return x
  }
}

-- Compare actual method bodies emitted by both frontends.
#guard (parse "x > 0 && fits(uint8, x, 100 / x, y) else Large(x)").any fun p =>
  p.contract.methods == Guarded.methods

end TestSourceFits
