import Hence.Core.Spec.Meaning

/-! What the chain guarantees about every call. Statements about a specification alone need it too. -/
namespace Hence.Core.Spec

/-- Facts about a call that the chain guarantees. -/
structure Ctx.Real (c : Ctx) : Prop where
  sender : c.sender < 2^160
  self : c.self < 2^160
  value : c.value < 2^256
  balance : c.balance < 2^256
  time : c.time < 2^256
  /-- The caller pays before the call starts. -/
  funds : c.value ≤ c.balance

end Hence.Core.Spec
