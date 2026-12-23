import Hence.ThreePool.ResultBounds

namespace Hence.Tests.ResultBounds
open DSL.Fixed DSL.ThreePool.Math ThreePool

example {a b c r} (h : mulDiv a b c = some r) : r < 2^256 := by
  apply ResultBounds.mulDiv h

example {b u amp rate admin supply d0 net}
    (h : mint b u amp rate admin supply d0 = some net) : net.shares < 2^256 := by
  apply ResultBounds.mint h

example {b u amp rate admin supply d0 r f n s}
    (h : mint b u amp rate admin supply d0 = some ⟨r,f,n,s⟩) : s < 2^256 := by
  option_word h

example {b a amp fee admin supply net}
    (h : burn b a amp fee admin supply = some net) : net.shares < 2^256 := by
  apply ResultBounds.burn h

example {b amp rate supply shares i x y}
    (h : single b amp rate supply shares i = some (x,y)) : x < 2^256 := by
  apply ResultBounds.single h

example {b amp fee admin i j dx x y}
    (h : exchange b amp fee admin i j dx = some (x,y)) : x < 2^256 := by
  apply ResultBounds.exchange h

example {x y r} (h : sub x y = some r) : x < 2^256 → r < 2^256 := by
  fail_if_success (have : r < 2^256 := by option_word h)
  intro hx
  apply ResultBounds.sub h hx

-- Neither unchecked input is bounded by a test for subtraction underflow.
#guard sub (2^256) 0 == some (2^256)

-- The first result is unrestricted. Its consumers check their result.
private def varied (x y d : Nat) : Option (Nat × Nat) := do
  let t ← sub x y
  if t = 0 then return (t, ← DSL.Checked.add t d)
  let p ← DSL.Checked.mul t y
  return (t, ← DSL.Checked.div p d)

example {x y d a b} (h : varied x y d = some (a,b)) : b < 2^256 := by
  fail_if_success (have : a < 2^256 := by option_word h)
  option_word h using (fun p : Nat × Nat => InWord p.2)

-- A zero budget can return an out-of-range seed even if every update is checked.
private def step (x : Nat) := DSL.Checked.add x 2

example {n x r} (h : iterate step (n+1) x = some r) : r < 2^256 := by
  option_word h

example {n x r} {f : Nat → Option Nat} (pos : 0 < n)
    (ok : ∀ i, Optional InWord (f i)) (h : iterate f n x = some r) : r < 2^256 := by
  option_word h

example {n x r} (h : iterate step n x = some r) : x < 2^256 → r < 2^256 := by
  fail_if_success (have : r < 2^256 := by option_word h)
  intro hx
  option_word h

#guard iterate step 0 (2^256) == some (2^256)
#guard iterate step 1 (2^256) == none

#print axioms Hence.ThreePool.ResultBounds.mint
#print axioms Hence.ThreePool.ResultBounds.single

end Hence.Tests.ResultBounds
