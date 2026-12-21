import Hence.DSL.PoolSource
import Hence.IR.Parameters
import Hence.DSL.Examples.V1
import Hence.DSL.Examples.Liquidity
import Hence.DSL.Examples.Stable

open Hence.DSL

namespace PoolSourceTests

def v1 := include_str "../examples/pools/projects/FullV1.hence"
def fee := include_str "../examples/pools/projects/FeeV1.hence"
def lp := include_str "../examples/pools/projects/FullLiquidity.hence"
def feeLP := include_str "../examples/pools/projects/FeeLiquidity.hence"

def stable := include_str "../examples/pools/projects/FullStable.hence"

def decode (text : String) (links := [256,30,40]) :=
  (PoolSource.parse (text.toUTF8.data.toList.map UInt8.toNat) links).toOption

private def v1Family (v : Nat → Nat) :=
  Examples.V1.bind ⟨256,30,40⟩ (by decide +kernel) (netPermille := v 0)
#guard ((decode fee).bind fun c => Hence.IR.Parameters.infer c 1 v1Family) == some [995]
#guard (Hence.IR.Parameters.infer Examples.V1 2 v1Family).isNone

#guard decode v1 == some Examples.V1
#guard decode fee == some (Examples.V1.bind ⟨256,30,40⟩ (by decide +kernel) (netPermille := 995))
#guard decode (fee.replace "995" "997") == some Examples.V1
#guard (decode (fee.replace "995" "1000")).isNone
#guard (decode (fee.replace "995" "342")).isNone
#guard (decode (fee.replace "995" "995 const netPermille = 998")).isNone
#guard (decode (fee.replace "state reserveA:" "state netPermille: Nat state reserveA:")).isNone
#guard (decode (fee.replace "let net =" "let netPermille =")).isNone
#guard (decode (fee.replace "let net =" "netPermille =")).isNone

-- The V1 quote caps only the input used for pricing. This bound is sharp
-- on the range accepted by the quote proof. One step lower already changes
-- the rounded output before the subsequent token transfer is attempted.
example (n : Nat) : 343 ≤ n ↔ 1000 * (10^24)^2 ≤ n * 2^161 := by omega

example : let x := 10^24
          let price := fun dx : Nat => 342 * dx * x / (1000 * x + 342 * dx)
          price (2^161) < price (2^256 - 1) := by decide +kernel

#guard decode lp == some Examples.Liquidity
#guard decode feeLP == some (Examples.Liquidity.bind ⟨256,30,40⟩ (by decide +kernel) (netPermille := 995))
#guard decode (feeLP.replace "995" "997") == some Examples.Liquidity
-- The explicit rate remains part of the source claim even at the default value.
#guard (PoolSource.parseWithRate ((feeLP.replace "995" "997").toUTF8.data.toList.map UInt8.toNat)
  [256,30,40]).toOption == some (Examples.Liquidity, some 997)
#guard (decode (feeLP.replace "995" "1000")).isNone
#guard (decode (feeLP.replace "995" "342")).isNone
#guard (decode (feeLP.replace "995" "995 const netPermille = 998")).isNone
#guard (decode (feeLP.replace "let net =" "netPermille =")).isNone
#guard decode (v1.replace "net" "afterFee") == some Examples.V1
#guard decode (lp.replace "&&" "\r\n require") == some Examples.Liquidity
#guard decode (v1.replace "dy >= minimum" "minimum <= dy") == some Examples.V1
#guard decode (v1.replace "997 * dx" "(997 * dx)") == some Examples.V1
#guard decode v1 [32,33,34] == some (Examples.V1.bind ⟨32,33,34⟩ (by decide +kernel))
#guard decode lp [32,33,34] == some (Examples.Liquidity.bind ⟨32,33,34⟩ (by decide +kernel))
#guard (decode v1 [32,33,33]).isNone
#guard (decode lp [32,33,2^160]).isNone
#guard (decode v1 [32,33,10]).isNone

/-- Each edit preserves the ABI. The parser must reflect it in the AST. -/
def changed (text : String) (contract : Contract) (edits : List (String × String))
    (links := [256,30,40]) : Bool :=
  edits.all fun (a,b) =>
    match decode (text.replace a b) links with
    | none => false
    | some c => c != contract && c.abi == contract.abi

#guard changed v1 Examples.V1 [
  ("997 * dx", "998 * dx"), (" + 1", " + 2"),
  ("require x > 0", "require x >= 0"), ("dy >= minimum", "dy > minimum"),
  ("shares * initialB", "shares * reserveB"), ("sum(Provider.units) = shares", "sum(Provider.units) = reserveA"),
  ("amount, dy)", "amount, amount)"), ("pool, amount)", "msg.sender, amount)"),
  ("collect(assetA, a)", "collect(assetB, a)"), ("reserveA += amount", "reserveA -= amount"),
  ("reservesA() = reserveA", "reservesA() = reserveB"), ("return dy", "return 0"),
  ("Swap(msg.sender, input, dx, dy)", "Swap(msg.sender, output, dx, dy)")]
#guard changed lp Examples.Liquidity [
  ("10^36", "10^35"), ("shares - 1", "shares - 2"), ("src.units = ?", "src.units -= amount"),
  ("reserveB -= b", "reserveB += b"), ("buy(assetA, assetB", "buy(assetB, assetA")]

#guard [("guard transient",""), ("certified Token","assuming Token"), ("links distinct","links"),
    ("let net", "let dx"), ("reserveA += amount", "amount += amount"),
    ("call asset.transferFrom", "call pool.transferFrom"),
    ("require x > 0", "require minimum >= unknown"), ("require shares == 0", "require shares == true"),
    ("pool, amount)", "pool, pool)"), ("amount, minimum)", "amount)"),
    ("require x > 0", "settle(assetA,assetB,x,y)"), ("let net", "let net: Nat"),
    ("collect(input, dx)", "collect(lp, dx)"), ("return dx", "return dx return dx"),
    ("let lp = Provider(msg.sender)", "let lp = pool")].all fun (a,b) => (decode (v1.replace a b)).isNone
#guard [("reserveB, amount, minimum)", "reserveA, amount, minimum)"),
    ("x: storage UInt", "x: UInt"), ("y: storage UInt", "y: storage Provider"),
    ("reserveA, reserveB, amount", "reserveA, amount, amount")].all fun (a,b) =>
  (decode (lp.replace a b)).isNone
#guard (decode (v1 ++ "\n#eval IO.println 42")).isNone
#guard (decode (lp ++ "\nend Hence")).isNone

def coins := [257,30,40,50]

#guard decode stable coins == some Examples.Stable
#guard decode (stable.replace "scale" "scaleB") coins == some Examples.Stable
#guard decode stable [41,42,43,44] == some (Examples.Stable.bind ⟨41,42,43,44⟩ (by decide +kernel))
#guard (decode stable).isNone
#guard changed stable Examples.Stable [
  ("2500", "2000"), ("10^12", "10^11"), ("unitOut * 2", "unitOut * 3"),
  ("output.accrued += admin", "input.accrued += admin"),
  ("provider = msg.sender", "provider = pool"), ("d^4", "d^3"),
  ("x+dx", "x+dx+1"), ("27*x*y*z", "28*x*y*z"), (">= shares", ">= shares+1"),
  ("5999*d", "5998*d"), ("coinC, 1, scale", "coinC, 1, 1"),
  ("+ fee <= dy", "+ admin <= dy"),
  ("adminFees(token: Coin) = token.accrued", "adminFees(token: Coin) = token.reserve")] coins
#guard [("let w =", "let x ="), ("27*x*y*z", "27*x*x*z"),
    ("d = min ?", "d = max ?"), ("dy = max ?", "dy = min ?"),
    ("dy > 0", "dy >= 0"), ("x+dx", "x+dy"), ("y-dy", "dy-y"),
    ("y-dy", "y-dy-dy"), (">= d }", ">= dy }"), ("input.reserve", "input.units"),
    ("swapAB(amount, minimum)", "swapAB(minimum, amount)"),
    ("provider = msg.sender", "provider = quantity"),
    ("asset: Coin", "asset: Asset"), ("token: Coin", "token: Provider"),
    ("5999*d*w", "5999*d*unknown"), ("5999*d*w", "5999*d*w+1"),
    ("require call asset.transferFrom", "require call pool.transferFrom")].all fun (a,b) =>
  (decode (stable.replace a b) coins).isNone

end PoolSourceTests
