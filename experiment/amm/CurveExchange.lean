import amm.Root
import amm.Settlement
import generated.Reserves

namespace Curve3Pool
open Curve3Pool.Field
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

structure Order where
  pool : Pool
  i : Coin
  j : Coin
  received : Nat
  ann : Nat

namespace Order
variable (o : Order)

-- Ordering matters for the two intermediate integer divisions of get_y.
def first : Coin := if o.j = 0 then 1 else 0
def last : Coin := if o.j = 2 then 1 else 2
def d := Curve.solveD o.ann (normalized o.pool 0) (normalized o.pool 1) (normalized o.pool 2)
def reserveIn (k : Coin) := normalized o.pool k + if k = o.i then o.received * unit k else 0
def x := o.reserveIn o.first
def z := o.reserveIn o.last
def y := Curve.solveY o.ann o.x o.z o.d
def initial := normalized o.pool o.j
def gross := o.initial - o.y - 1

def certificate (ε : Tolerance) (r s : Nat) : Bool :=
  decide (o.i ≠ o.j ∧ o.y+1 ≤ o.initial) &&
    bracket o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) o.d r ε &&
    bracket o.ann o.x o.y o.z o.d s ε

def correct (ε : Tolerance) (fee adminFee : Nat) : Prop :=
  let u := unit o.j
  let payout := Curve.paid o.gross fee u
  let admin := adminAmount o.gross fee adminFee u
  let quoted := Curve.quote o.gross fee u
  o.i ≠ o.j ∧
  trade o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) o.x o.y o.z o.d ε ∧
  o.gross + o.y + 1 = o.initial ∧
  fees o.gross fee adminFee u payout admin ∧ get_dy o.gross fee u quoted ∧
  payout ≤ quoted ∧ quoted ≤ payout + 1 ∧
  ∃! t, Protocol.Equations (exchange o.i o.j o.received payout admin) o.pool t ∧
    t shares = o.pool shares ∧ 0 < t (reserve o.j)

theorem ofTrade {ε : Tolerance} {f a : Nat} (hne : o.i ≠ o.j)
    (price : trade o.ann (normalized o.pool o.first) o.initial (normalized o.pool o.last) o.x o.y o.z o.d ε)
    (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) : o.correct ε f a := by
  have le := price.2.2
  have hu : 0 < unit o.j := by unfold unit; split <;> decide
  obtain ⟨feesOk,viewOk,lo,hi⟩ := exactFees o.gross f a (unit o.j) hf ha hu
  have sum : o.gross + o.y + 1 = o.initial := by unfold gross; omega
  refine ⟨hne,price,sum,feesOk,viewOk,lo,hi,
    oneSettlement _ _ _ _ _ _ _ _ _ hne feesOk ?_⟩
  change o.gross + 1 ≤ o.initial
  omega

theorem valid {ε : Tolerance} {r s f a : Nat} (h : o.certificate ε r s)
    (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) : o.correct ε f a := by
  simp only [certificate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hne,le⟩,before⟩,after⟩ := h
  exact o.ofTrade hne ⟨root before,root after,le⟩ hf ha
end Order

namespace Grid
def orders : List Order := Curve.Grid.pools.flatMap fun (x,y,z) =>
  let p : Pool := fun
    | .shares => x+y+z -- synthetic supply, independent of the pricing calculation
    | .reserve i => if i = 0 then x else if i = 1 then y / Curve.scale else z / Curve.scale
  let pairs : List (Coin × Coin) := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
  pairs.flatMap fun (i,j) =>
    [1,7,999,1000,123457,750000].map fun n =>
      ⟨p,i,j,n * (10^18 / unit i),Curve.Sample.ann⟩

theorem checked : orders.length = 72 ∧
    orders.all (fun o => o.certificate ⟨1,0⟩ 1 1) = true := by decide +kernel

theorem verify {o : Order} (h : o ∈ orders) (f a : Nat)
    (hf : f ≤ Curve.feeBase) (ha : a ≤ Curve.feeBase) :
    o.correct ⟨1,0⟩ f a :=
  o.valid (List.all_eq_true.mp checked.2 _ h) hf ha
end Grid
#print axioms Order.valid
#print axioms Grid.verify
end Curve3Pool
