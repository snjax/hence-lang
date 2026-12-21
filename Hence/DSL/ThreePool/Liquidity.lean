import Hence.DSL.ThreePool.Math
import Hence.DSL.Checked.Scale

namespace Hence.DSL.ThreePool.Math

def zipCoins (f : Nat → Nat → Option Nat) (a b : Triple) : Option Triple := do
  return ⟨← f a.x b.x, ← f a.y b.y, ← f a.z b.z⟩

def perCoin (f : Nat → Option Nat) : Option Triple := do
  return ⟨← f 0, ← f 1, ← f 2⟩

def ruleBytes := (include_str "ThreePool.hence").toUTF8.data.toList.map UInt8.toNat

structure Governance where
  maxFee : Nat := 5 * 10^9
  maxAdminFee : Nat := 10^10
  adminDelay : Nat := 3 * 86400
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Limits on queued changes. The historical constructor takes its initial
    rates independently. The delay is shared by both proposal types. -/
def governanceFor (raw : List Nat) : Except String Governance := do
  let (args, _) ← Checked.Scale.parameters raw "ThreePool"
  let mut g : Governance := {}
  for (key, value) in args do
    match key with
    | "maxFee" => g := { g with maxFee := value }
    | "maxAdminFee" => g := { g with maxAdminFee := value }
    | "adminDelay" => g := { g with adminDelay := value }
    | _ => throw s!"unknown governance constant {key}"
  unless g.maxFee ≤ feeDenominator && g.maxAdminFee ≤ feeDenominator do
    throw "fee limits must not exceed the fee denominator"
  unless g.adminDelay > 0 do throw "expected a positive adminDelay"
  return g

def lpRate : Nat → Option Nat := by_elab
  Checked.Scale.quote (include_str "ThreePool.hence") "ThreePool" "lpRate" ``mulDiv

/-- Split a fee in native units. The invariant used for mint/burn excludes
    the entire charge. Only the admin part leaves the LP's reserves. -/
structure Settlement where
  reserves : Triple
  fees : Triple
  pricedD : Nat
  deriving Repr, DecidableEq

def settle (balances updated : Triple) (amp rate admin d0 d1 : Nat) : Option Settlement := do
  let fees ← perCoin fun i => do
    let ideal ← mulDiv d1 (balances.get i) d0
    let actual := updated.get i
    charge (UInt.subExact (max ideal actual) (min ideal actual)
      (Nat.le_trans (Nat.min_le_left ..) (Nat.le_max_left ..))) rate
  let surplus ← perCoin fun i => charge (fees.get i) admin
  let reserves ← zipCoins sub updated surplus
  let pricedD ← getD_mem (← zipCoins sub updated fees) amp
  return ⟨reserves,fees,pricedD⟩

def estimate (balances amounts : Triple) (amp : Nat) (deposit : Bool) :
    Option (Nat × Nat) := do
  let d0 ← getD_mem balances amp
  let adjusted ← zipCoins (if deposit then add else sub) balances amounts
  let d1 ← getD_mem adjusted amp
  return (d0,d1)

def lpQuote (d0 d1 supply : Nat) (deposit : Bool) := do
  let diff ← if deposit then sub d1 d0 else sub d0 d1
  mulDiv diff supply d0

structure Change where
  reserves : Triple
  fees : Triple
  invariant : Nat
  shares : Nat
  deriving Repr, DecidableEq

def mint (balances updated : Triple) (amp rate admin supply d0 : Nat) : Option Change := do
  let d1 ← getD_mem updated amp
  guard (d0 < d1)
  if supply = 0 then return ⟨updated,⟨0,0,0⟩,d1,d1⟩
  let net ← settle balances updated amp rate admin d0 d1
  let shares ← lpQuote d0 net.pricedD supply true
  return ⟨net.reserves,net.fees,d1,shares⟩

def burn (balances amounts : Triple) (amp fee admin supply : Nat) : Option Change := do
  guard (supply ≠ 0)
  let rate ← lpRate fee
  let updated ← zipCoins sub balances amounts
  let d0 ← getD_mem balances amp
  let d1 ← getD_mem updated amp
  let net ← settle balances updated amp rate admin d0 d1
  let shares ← lpQuote d0 net.pricedD supply false
  guard (shares ≠ 0)
  return ⟨net.reserves,net.fees,d1,← add shares 1⟩

/-- Gross and net amounts are solved at the same target invariant. -/
def single (balances : Triple) (amp rate supply shares i : Nat) : Option (Nat × Nat) := do
  guard (i < 3)
  let xp ← norm balances
  let d0 ← getD xp amp
  let d1 ← sub d0 (← mulDiv shares d0 supply)
  let y ← getYD xp amp i d1
  let gross ← div (← sub (xp.get i) y) (unit i)
  let reduced ← perCoin fun j => do
    let x := xp.get j
    let target ← mulDiv x d1 d0
    let delta ← if j = i then sub target y else sub x target
    sub x (← charge delta rate)
  let rest ← getYD reduced amp i d1
  let dy ← sub (reduced.get i) rest
  let paid ← div (← sub dy 1) (unit i)
  return (paid,← sub gross paid)

end Hence.DSL.ThreePool.Math
