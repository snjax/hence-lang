import FormalEVM.DSL.Fixed.Bounds
import FormalEVM.DSL.Fixed.Syntax

namespace TestBounds
open FormalEVM DSL.Fixed
open scoped FormalEVM.DSL.Fixed

structure Meter where
  fuel : Nat
  last : Nat

def safe (s : Meter) := InWord s.fuel ∧ InWord s.last
def request : Request := ⟨400,⟨"value",[],[.scalar .uint],true⟩,[]⟩
def poll : Flow Nat := .call request fun
  | .returned [x] => .done x
  | _ => .fail

def safeMethods : List (Endpoint Meter) := api (s,msg) {
  view fuel() : uint256 => pure s.fuel
  external deposit(rate: uint256, amount: uint256) => do
    let cost ← DSL.Checked.mul rate amount
    let fresh ← DSL.Checked.add s.fuel cost
    return {state := ⟨fresh,msg.time⟩}
  external consume(denominator: uint256) => do
    let cost ← DSL.Checked.div s.fuel denominator
    let rest ← DSL.Checked.sub s.fuel cost
    return {state := {s with fuel := rest}}
  external load() => do
    let x ← poll
    insist (x < 2^256) "out of range"
    return {state := {s with fuel := x}}
}

def unsafePeer : List (Endpoint Meter) := api (s,_msg) {
  external load() => do
    let x ← poll
    return {state := {s with fuel := x}}
}

def unchecked : List (Endpoint Meter) := api (s,msg) {
  external deposit(n: uint256) => pure {state := ⟨s.fuel+n,msg.time⟩}
}

example : Stable safe safeMethods := by
  verify_bounds safeMethods with [safe] using [] finish assumption

example : True := by
  fail_if_success
    have wrong : Stable safe unsafePeer := by
      verify_bounds unsafePeer with [safe] using [] finish assumption
  fail_if_success
    have wrong : Stable safe unchecked := by
      verify_bounds unchecked with [safe] using [] finish assumption
  trivial

example : unsafePeer[0].run ⟨0,1⟩ ⟨1,2,3⟩ [] false false [(request,.returned [2^256])] =
    some (.success {state := ⟨2^256,1⟩}) := by rfl
example : unchecked[0].run ⟨2^256-1,1⟩ ⟨1,2,3⟩ [1] false false [] =
    some (.success {state := ⟨2^256,3⟩}) := by rfl

end TestBounds
