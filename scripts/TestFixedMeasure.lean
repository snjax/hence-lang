import FormalEVM.DSL.Fixed.Measure

namespace CheckMeasure

structure State where
  left : Nat
  right : Nat
  reserve : Nat

def val : State → Nat := fixed_measure State from "left + 2 * (right + reserve)"
example (s) : val s = s.left + 2 * (s.right + s.reserve) := rfl

example : True := by
  fail_if_success let _bad : State → Nat := fixed_measure State from "unused"
  fail_if_success let _bad : State → Nat := fixed_measure State from "left - right"
  fail_if_success let _bad : State → Nat := fixed_measure State from "left/0"
  fail_if_success let _bad : State → Nat := fixed_measure State from "left left"
  fail_if_success let _bad : State → Nat := fixed_measure State from "msg.sender"
  fail_if_success let _bad : State → Nat := fixed_measure State from "by exact 1"
  trivial

end CheckMeasure
