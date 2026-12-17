import FormalEVM.IR.FixedEntry

namespace FormalEVM.IR.Auto.Batch.Timed.Calls
open EVM DSL.Fixed

/-- Exact router price at an ABI selector, independent of the rest of calldata.
    The indexed variant also accounts for its group entry and miss branch. -/
def routing (p : Bucket.Plan) (tag : Nat) :=
  if Packed.active p then Packed.price p tag
  else if GatedBucket.indexed p then
    let ms := Bucket.group p (p.mode.index tag)
    GatedBucket.headCost p.mode (GatedBucket.absolute p) +
      ((if ms.isEmpty then 0 else 1) + Region.charge Bucket.Method.tag tag ms +
        if (Region.lookup Bucket.Method.tag tag ms).isSome then 0
        else (if ms.isEmpty then 0 else 11) + Bucket.missCost p)
  else 11 + Region.charge Bucket.Method.tag tag p.methods

/-- Start at PC 0 with this gas. This includes the lock test, selector and
    length checks, and, for a mutable endpoint, lock acquisition. The body
    estimate already includes the terminal lock release where applicable. -/
def frameCost (p : Bucket.Plan) (tag size : Nat) (isView : Bool) (body : Nat) :=
  115 + (routing p tag + (if tag % 256 = 0 then 22 else 0) + Bucket.gateCost size) +
    (if isView then 0 else 105) + body

def frameEstimate (p : Bucket.Plan) (h : Header) (body : Nat) :=
  frameCost p (FixedEntry.tag h) h.size h.view body

theorem frameEstimate_eq {p : Bucket.Plan} {f : World.Frame} {h : Header} {budget : Nat}
    (hit : Region.sig (World.Pure.input f) = FixedEntry.tag h)
    (allow : Region.allowed h.size (World.Pure.input f)) :
    frameEstimate p h budget = FixedEntry.fee p f h + (if h.view then 0 else 105) + budget := by
  have long : 4 ≤ (World.Pure.input f).data.length :=
    Nat.le_trans (Nat.le_add_right 4 _) allow.2
  simp only [frameEstimate,frameCost,FixedEntry.fee,GatedBucket.gateFee,FixedEntry.charge_eq,long,
    ↓reduceIte,GatedBucket.cost,Bucket.groupCost,GatedLinear.cost,hit,routing]

end FormalEVM.IR.Auto.Batch.Timed.Calls
