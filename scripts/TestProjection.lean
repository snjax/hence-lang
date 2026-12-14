import FormalEVM.ThreePool.Projection
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.QuoteBindings
import FormalEVM.ThreePool.RemoveBindings
import FormalEVM.ThreePool.EventBindings
import FormalEVM.ThreePool.Single
import FormalEVM.ThreePool.Trade
import FormalEVM.ThreePool.SingleWrite
import FormalEVM.ThreePool.Virtual

/-! The proof steps refer to the actual method predicates. Changes in a
method's assumptions must be visible at these regression checks. -/
namespace TestProjection
open FormalEVM EVM IR.Auto IR.Auto.FrameProof ThreePool DSL.ThreePool
variable {a : Pool} {s : Storage.State}

example (h : Ready a s) : Surface.Represents fields a s := h.getters
example (h : Ready a s) : Eventful.Ready removeWords storage a s := by pool_widths h
example (h : Ready a s) : removeWords a := by pool_widths h
example (h : Ready a s) : Eventful.Ready quoteWords storage a s := by pool_widths h
example (h : Ready a s) : queued a := by pool_widths h
example (h : Ready a s) : Eventful.Ready remoteWords storage a s := by pool_widths h
example (h : Ready a s) : Eventful.Ready ampWords storage a s := by pool_widths h
example (h : Ready a s) : Eventful.Ready queued storage a s := by pool_widths h
example (h : Ready a s) : a.fee < modulus := by pool_widths h
example (h : Ready a s) : Eventful.Ready removeWords storage a s := by pool_widths h [removeWords, remoteWords]
example (h : Ready a s) : Eventful.Ready singleWriteWords storage a s := by pool_widths h
example (h : Ready a s) : Eventful.Ready tradeWords storage a s := by pool_widths h
example (h : Ready a s) : Eventful.Ready virtualWords storage a s := by pool_widths h
example (h : Ready a s) : Eventful.Ready singleWords storage a s := by pool_widths h

example (_h : Ready a s) : True := by
  fail_if_success
    have bad : a.adminFee < 2^160 := by pool_widths _h
  trivial

end TestProjection

/-! A different layout exercises non-uint widths, a reordered projection,
a zero-length array and a slot mismatch. -/
namespace TestProjection.Mixed
open FormalEVM IR.Auto IR.Auto.FrameProof IR.Auto.Surface EVM
structure Other where
  x : Nat
  y : Nat
  z : Nat
  enabled : Nat
  who : Nat

def storage (o : Other) := [o.x,o.y,o.z,o.enabled,o.who]
def arrayMember (o : Other) (i : Nat) := if i = 0 then o.x else o.y
def rows : List (FieldRead Other) := [
  scalar "who" 4 .address Other.who, array "items" 0 2 .uint arrayMember,
  scalar "enable" 3 .bool Other.enabled, scalar "rate" 2 .int128 Other.z,
  array "empty" 5 0 .address arrayMember]
def mixed (o : Other) := o.who < 2^160 ∧ o.enabled < 2 ∧
  (o.z < 2^127 ∨ (2^256 - 2^127 ≤ o.z ∧ o.z < 2^256))
theorem correct : Projection rows storage := by verify_projection rows
example (o : Other) : Narrow rows o ↔ mixed o := by verify_narrow rows with [mixed, arrayMember]
example (o : Other) (s : Storage.State) (fit : Fits storage o s) (valid : s.Valid) :
    o.y < 2^256 := by
  derive_widths (fit.words valid (by change 5 ≤ _; decide)), True.intro using storage []
example (o : Other) (s : Storage.State) (fit : Fits storage o s) (valid : s.Valid) :
    Represents rows o s ↔ Narrow rows o := correct.represents_iff fit valid (by change 5 ≤ _; decide)

example (o : Other) (s : Storage.State) (_fit : Fits storage o s) (_valid : s.Valid) : True := by
  fail_if_success
    have bad : o.who < 2^160 := by
      derive_widths (_fit.words _valid (by change 5 ≤ _; decide)), True.intro using storage []
  trivial

def misaligned : List (FieldRead Other) := [scalar "enable" 2 .bool Other.enabled]
example : True := by
  fail_if_success
    have bad : Projection misaligned storage := by verify_projection misaligned
  trivial
end TestProjection.Mixed
