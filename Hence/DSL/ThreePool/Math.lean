import Hence.DSL.Checked.Adjustment
import Hence.DSL.UInt

/-!
Integer model of the original three-asset pool. Inputs are decoded uint256
values. Every economic intermediate is natural and operations that would
fail in the checked arithmetic of the historical contract return none.
Scaled reserves always retain the contract's coin order, even for a quote
between the second and first coins.
-/
namespace Hence.DSL.ThreePool.Math

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def Triple.get (b : Triple) : Nat → Nat
  | 0 => b.x
  | 1 => b.y
  | 2 => b.z
  | _ => 0

def Triple.set (b : Triple) (i n : Nat) : Triple :=
  match i with
  | 0 => {b with x := n}
  | 1 => {b with y := n}
  | 2 => {b with z := n}
  | _ => b

def Triple.Fits (b : Triple) : Prop := b.x < 2^256 ∧ b.y < 2^256 ∧ b.z < 2^256

def precision : Nat := 10^18
def ruleBytes := (include_str "ThreePool.hence").toUTF8.data.toList.map UInt8.toNat

/-- Coin 0 uses 18 decimals. The two other assets share a denomination.
    Keep reserves in native units and normalize them only for pricing. -/
def pairedExponent (raw : List Nat) : Except String Nat := do
  let (params, _) ← Checked.Scale.parameters raw "ThreePool"
  let d := (params.lookup "pairedDecimals").getD 6
  if h : d ≤ 18 then return UInt.subExact 18 d h
  else throw "pairedDecimals must be at most 18"

def pairedScaleFor (raw : List Nat) : Except String Nat :=
  (pairedExponent raw).map (10 ^ ·)

-- Replay orients checked products of powers before eliminating binds.
-- Keep the power explicit so a new denomination uses the same proof rule.
def unit (i : Nat) : Nat :=
  if i = 0 then 1 else 10 ^ (by_elab
    match pairedExponent ruleBytes with
    | .ok e => return Lean.toExpr e
    | .error reason => Lean.throwError reason)

def pairedScale : Nat := unit 1
def rate (i : Nat) : Nat := unit i * precision

def chargeSource (raw : List Nat) :=
  Checked.ProductRate.source raw "ThreePool" "lpRate" "charge" (10^10)

def feeDenominator : Nat := by_elab
  match Checked.ProductRate.divisor (chargeSource ruleBytes) with
  | .ok d => return Lean.toExpr d
  | .error reason => Lean.throwError reason

abbrev feeBias : Nat := by_elab
  match Checked.ProductRate.parameters (chargeSource ruleBytes) with
  | .ok (_, bias) => return Lean.toExpr bias
  | .error reason => Lean.throwError reason

export DSL.Checked (add sub mul div)
def mulDiv (x y d : Nat) : Option Nat := do div (← mul x y) d

/-- The interpolation truncates the distance moved, including on a descent. -/
def ramp (initial future t0 t1 time : Nat) : Option Nat := do
  if t1 ≤ time then return future
  let elapsed ← sub time t0
  let duration ← sub t1 t0
  if h : initial < future then
    add initial (← mulDiv (UInt.subExact future initial (Nat.le_of_lt h)) elapsed duration)
  else
    sub initial (← mulDiv (UInt.subExact initial future (Nat.le_of_not_gt h)) elapsed duration)

/-- Retain the checked multiplication before cancellation of the common precision. -/
def norm (b : Triple) : Option Triple := do
  return ⟨← mulDiv b.x (rate 0) precision, ← mulDiv b.y (rate 1) precision,
    ← mulDiv b.z (rate 2) precision⟩

/-- The cap returns the current value. The older three-coin pool did not
    reject a final difference larger than one after the 255th update. -/
def iterate (step : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, v => some v
  | k+1, v => do
    let w ← step v
    if v ≤ w+1 ∧ w ≤ v+1 then return w
    iterate step k w

/-- One invariant update. The three successive divisions cannot be fused,
    as each rounds down before the next multiplication. -/
def dStep (a b c u v d : Nat) : Option Nat := do
  let p ← mulDiv d d a
  let p ← mulDiv p d b
  let p ← mulDiv p d c
  let left ← add u (← mul 3 p)
  let right ← add (← mul v d) (← mul 4 p)
  mulDiv left d right

def getD (xp : Triple) (amp : Nat) : Option Nat := do
  let s ← add (← add xp.x xp.y) xp.z
  if s = 0 then return 0
  let ann ← mul 3 amp
  let u ← mul ann s
  let v ← sub ann 1
  let a ← mul 3 xp.x
  let b ← mul 3 xp.y
  let c ← mul 3 xp.z
  iterate (dStep a b c u v) 255 s

def getD_mem (balances : Triple) (amp : Nat) : Option Nat := do
  getD (← norm balances) amp

def yStep (b c d y : Nat) : Option Nat := do
  let num ← add (← mul y y) c
  let den ← sub (← add (← mul 2 y) b) d
  div num den

/-- The two retained coordinates are passed in ascending index order.
    Both exact-input quotes and single-coin exits use this solver. -/
def solveY (x z amp d : Nat) : Option Nat := do
  let ann ← mul 3 amp
  let s ← add x z
  let c ← mulDiv d d (← mul 3 x)
  let c ← mulDiv c d (← mul 3 z)
  let c ← mulDiv c d (← mul 3 ann)
  let b ← add s (← div d ann)
  iterate (yStep b c d) 255 d

def getYD (xp : Triple) (amp j d : Nat) : Option Nat :=
  match j with
  | 0 => solveY xp.y xp.z amp d
  | 1 => solveY xp.x xp.z amp d
  | 2 => solveY xp.x xp.y amp d
  | _ => none

def getY (xp : Triple) (amp i j x : Nat) : Option Nat := do
  guard (i < 3 ∧ j < 3 ∧ i ≠ j)
  getYD (xp.set i x) amp j (← getD xp amp)

def outputSource (raw : List Nat) : Except String Checked.Expr := do
  let rules ← Checked.Scale.declarations raw "ThreePool" "lpRate"
  return rules.output.getD (.bin .sub (.arg 0) (.lit 1))

def outputRule : Checked.Expr := by_elab
  match Checked.Adjustment.select (outputSource ruleBytes) with
  | .ok e => return Lean.toExpr e
  | .error reason => Lean.throwError reason

def swapOutput (delta : Nat) := Checked.Adjustment.apply delta outputRule

/-- Gross output in scaled units, before fees and conversion to coin units. -/
def gross (xp : Triple) (amp i j dx : Nat) (underlying : Bool) : Option Nat := do
  guard (i < 3 ∧ j < 3 ∧ i ≠ j)
  let delta ← if underlying then mul dx (unit i) else mulDiv dx (rate i) precision
  let x ← add (xp.get i) delta
  let y ← getY xp amp i j x
  swapOutput (← sub (xp.get j) y)

def charge (amount fee : Nat) : Option Nat :=
  match feeBias with
  | 0 => mulDiv amount fee feeDenominator
  | k+1 => do div (← add (k+1) (← mul amount fee)) feeDenominator

def payout (j n : Nat) : Option Nat := mulDiv n precision (rate j)

/-- In both public quotes the fee is charged after rescaling to coin units. -/
def getDy (balances : Triple) (amp fee i j dx : Nat) (underlying : Bool := false) :
    Option Nat := do
  let g ← gross (← norm balances) amp i j dx underlying
  let dy ← if underlying then div g (unit j) else payout j g
  sub dy (← charge dy fee)

/-- For a trade the fee is charged before rescaling. The caller supplies
    the actual receipt of coin 2 after the token's transfer charge.
    Return the amount paid and the amount reserved for the administrator. -/
def exchange (balances : Triple) (amp fee adminFee i j received : Nat) :
    Option (Nat × Nat) := do
  let g ← gross (← norm balances) amp i j received false
  let f ← charge g fee
  let dy ← payout j (← sub g f)
  let admin ← payout j (← charge f adminFee)
  return (dy,admin)

end Hence.DSL.ThreePool.Math
