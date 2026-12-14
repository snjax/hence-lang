import FormalEVM.DSL

namespace FormalEVM.DSL.Examples.TransitionChecks
open scoped FormalEVM.DSL.Syntax

interface Move {
  move(uint256): bool
  error Limit(uint256)
}

contract Pair implements Move {
  state left, right: Nat
  constructor() { left = 7 }

  transition shift(src: storage Nat, dst: storage Nat, value: Nat) {
    require value > 0 && value <= src else Limit(value)
    src -= value
    dst += value
    return true
  }
  external move(amount: Nat) = shift(left, right, amount)
}

contract Expanded implements Move {
  state left: Nat
  state right: Nat
  constructor() { left = 7 }

  external move(amount: Nat) {
    require amount > 0 else Limit(amount)
    require amount <= left else Limit(amount)
    left -= amount
    right += amount
    return true
  }
}

-- Includes the inferred signature, rule order, typed errors and actual update targets.
theorem exactExpansion : Pair = {Expanded with name := "Pair"} := rfl

-- An omitted scalar always starts at zero, including partial constructors.
theorem unusedZero {creator : Nat} {out : Outcome} {s : State}
    (h : Pair.initializes creator [] out s) : s (.scalar "right") = 0 := by
  obtain ⟨_,_,p,hp,_,hr⟩ := h
  change some ({result := .success 0, updates := [.assign (.scalar "left") 7]} : Plan) =
    some p at hp
  cases hp
  exact Plan.initial_zero hr (by simp [Update.target])

-- The ABI is closed. Storage parameters never escape as calldata arguments.
example : Pair.abi = Move := rfl
example : Pair.implementsABI {Move with functions :=
    [⟨"move", [.uint,.uint,.uint], .bool, .nonpayable⟩]} = false := by decide +kernel
example : Pair.implementsABI {Move with functions :=
    [⟨"move", [.uint], .uint, .nonpayable⟩]} = false := by decide +kernel
example : Pair.implementsABI {Move with functions :=
    [⟨"move", [.uint], .bool, .view⟩]} = false := by decide +kernel

-- A zero first operand must reject before evaluating the following division.
contract Bounds {
  error Bad()
  external check(amount: Nat) {
    require amount > 0 && 100 / amount > 0 else Bad()
  }
}
example : ((Bounds.method "check").bind (·.execute {args := [0]})).map (·.result) =
    some (.failure (.typed "Bad" [])) := by decide +kernel

contract Nested {
  state left, right: Nat
  transition credit(dst: storage Nat, n: Nat) { dst += n }
  transition distribute(x: storage Nat, y: storage Nat) {
    credit(y, 2)
    credit(x, 1)
  }
  external add() = distribute(left, right)
}
example : ((Nested.method "add").bind (·.execute {})).map (·.updates) =
    some [.credit (.scalar "right") 2, .credit (.scalar "left") 1] := by decide +kernel

/-- error: storage parameters must refer to different state variables -/
#guard_msgs in
contract SameSlot {
  state a: Nat
  transition shift(src: storage Nat, dst: storage Nat) { src -= 1 dst += 1 }
  external move() = shift(a, a)
}

/-- error: storage parameters must refer to different state variables -/
#guard_msgs in
contract Forwarded {
  state a: Nat
  transition shift(src: storage Nat, dst: storage Nat) { src -= 1 dst += 1 }
  transition forward(x: storage Nat) { shift(x, a) }
  external move() = forward(a)
}

/-- error: pass a Nat state variable to a storage parameter -/
#guard_msgs in
contract Copied {
  state a: Nat
  transition debit(src: storage Nat) { src -= 1 }
  external move() { let copy = a debit(copy) }
}

/-- error: pass a Nat state variable to a storage parameter -/
#guard_msgs in
contract Calldata {
  transition debit(src: storage Nat) { src -= 1 }
  external move(value: Nat) = debit(value)
}

/-- error: storage parameters are internal to a transition -/
#guard_msgs in
contract Exposed {
  external move(value: storage Nat) { value -= 1 }
}

/-- error: wrong transition argument count -/
#guard_msgs in
contract Missing {
  state a: Nat
  transition shift(src: storage Nat, dst: storage Nat) { src -= 1 dst += 1 }
  external move() = shift(a)
}

/-- error: duplicate state variable -/
#guard_msgs in
contract Duplicate {
  state a, a: Nat
}

end FormalEVM.DSL.Examples.TransitionChecks
