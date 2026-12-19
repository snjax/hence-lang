import Hence.DSL.Fixed.Contract
import Hence.IR.Auto.Batch.Invariant
import Hence.IR.Auto.Batch.Layout

open Hence DSL.Fixed DSL.Fixed.Concise

-- Both declarations must elaborate to the same slot order, constructor
-- arguments and predicate, including the order of conjuncts.
contract Original (s, _msg) {
  state coinX, coinY, x, y : UInt
  invariant s.coinX < 2^160
  invariant s.coinY < 2^160
  constructor(first : address, second : address) => return {coinX := first, coinY := second}
}

contract Shorter (s, _msg) {
  state coinX, coinY : address
  state x, y : UInt
  constructor(first : address, second : address) => return {coinX := first, coinY := second}
}

def originalSlots := flat_slots Original.State
def shorterSlots := flat_slots Shorter.State

example (a b x y : Nat) : originalSlots ⟨a, b, x, y⟩ = shorterSlots ⟨a, b, x, y⟩ := rfl
example (a b x y : Nat) : (declared_invariant Original) ⟨a, b, x, y⟩ =
    (declared_invariant Shorter) ⟨a, b, x, y⟩ := rfl
example : Original.init.inputs = Shorter.init.inputs := rfl
#guard match Shorter.init.init ⟨1, 2, 0⟩ [11, 22] with
  | .done s => shorterSlots s == [11, 22, 0, 0]
  | _ => false
#guard (Shorter.init.init ⟨1, 2, 0⟩ [11, 2^160]) matches .fail

-- Interleaving types preserves declaration order and all explicit conditions.
contract Mixed (pool, _msg) {
  state x : UInt
  state owner : address
  state y, z : UInt
  state peer : address
  invariant pool.x ≤ pool.y
  invariant pool.z ≤ pool.y
  view target() : address => pool.peer
}

def mixedSlots := flat_slots Mixed.State
example : (declared_invariant Mixed) = fun s =>
    ((s.owner < 2^160 ∧ s.peer < 2^160) ∧ s.x ≤ s.y) ∧ s.z ≤ s.y := rfl
#guard mixedSlots ⟨1, 2, 3, 4, 5⟩ == [1, 2, 3, 4, 5]
#guard match Mixed.init.init ⟨1, 2, 0⟩ [] with
  | .done s => mixedSlots s == [0, 0, 0, 0, 0]
  | _ => false

contract Legacy (s, _msg) {
  state x, y : UInt
}
example : (declared_invariant Legacy) = fun _ => True := rfl

/-- error: duplicate state field -/
#guard_msgs in
contract Duplicate (s, _msg) {
  state owner : address
  state amount, owner : UInt
}

/-- error: expected UInt or address for a state field -/
#guard_msgs in
contract Typo (s, _msg) {
  state value : UInt
  state peer : adress
}

-- No getter is required to protect a private address slot.
contract Directory (s, _msg) {
  state owner : address
  external assign(next : address) => update s { owner = next }
}

contract Unchecked (s, _msg) {
  state owner : address
  external assign(next : uint256) => update s { owner = next }
}

example : Stable Directory.invariant Directory.methods := by
  verify_state_invariant Directory.invariant finish omega

#guard_msgs (drop info) in
#check_failure (show Stable Unchecked.invariant Unchecked.methods from by
  verify_state_invariant Unchecked.invariant finish omega)

-- A contract emitted by another macro still recognizes the Nat type marker.
macro "legacy_record" n:ident : command =>
  `(contract $n (s, _msg) { state x : Nat })
legacy_record Nested

-- A transition has its own parameters, uses the enclosing state and frame,
-- and contributes no selector. The caller deliberately swaps its arguments.
contract Shared (s, msg) {
  state left, right : UInt
  internal assign(x, y) => update s { left = x, right = y }
  internal reset() => update s { left = msg.sender, right = 0 }
  internal set(x) => update s { left = x }
  external reverse(x : uint256, y : uint256) => assign (y, x)
  external clear() => reset ()
  external single(n : uint256) => set (n)
}

#guard Shared.methods.map (·.header.name) == ["reverse", "clear", "single"]
#guard match Shared.methods with
  | [a,b,c] =>
    let s : Shared.State := ⟨7,9⟩
    let msg : Context := ⟨4,1,2⟩
    match a.body s msg [5,6], b.body s msg [], c.body s msg [8] with
    | .done u, .done v, .done w =>
      [u.state.left,u.state.right,v.state.left,v.state.right,w.state.left,w.state.right] ==
        [6,5,4,0,8,9]
    | _,_,_ => false
  | _ => false

/-- error: wrong argument count for internal transition -/
#guard_msgs in
contract BadArity (s, msg) {
  state x : UInt
  internal take(a,b) => update s { x = a }
  external pay(n : uint256) => take (n)
}

/-- error: duplicate internal transition -/
#guard_msgs in
contract Repeated (s, msg) {
  state x : UInt
  internal take(a) => update s { x = a }
  internal take(b) => update s { x = b }
}

/--
error: Unknown identifier `outerArg`
---
error: cannot inspect Fixed dependency sorryAx, use a transparent definition
---
error: cannot inspect Fixed dependency sorryAx, use a transparent definition
-/
#guard_msgs (error, drop warning) in
contract Capture (s, _msg) {
  state x : UInt
  internal assign() => update s { x = outerArg }
  external pay(outerArg : uint256) => assign ()
}

-- Internal results compose without leaking into the ABI. Reusing a name
-- on either side of a bind must not change which frame a helper observes.
contract SharedValue (s, msg) {
  state value : UInt
  internal price(n) : UInt => do
    require (0 < n)
    let k ← checked (n + s.value)
    return k
  internal adjusted(n) : UInt => do
    let value ← price(n)
    let k ← checked (value + msg.sender)
    return k
  internal aliasOf(n) : UInt => adjusted(n)
  view direct(n : uint256) : uint256 => aliasOf(n)
  view nested(n : uint256) : uint256 => do
    let msg : Context := ⟨100, 0, 0⟩
    let s : Nat := 200
    let k ← adjusted (n)
    let value ← checked (k + msg.sender + s)
    return value
  external write(n : uint256) => do
    let value ← price(n)
    let k ← adjusted(value)
    update s { value = k }
  external confirm(n : uint256) : bool => do
    let value ← adjusted(n)
    update s { value = value }
}

#guard SharedValue.methods.map (·.header.name) == ["direct", "nested", "write", "confirm"]
#guard match SharedValue.methods with
  | [a,b,c,d] =>
    let run := fun (ep : Endpoint SharedValue.State) (n : Nat) => ep.body ⟨2⟩ ⟨7,1,0⟩ [n]
    match run a 3, run b 3, run c 3, run d 3, run d 0, run c (2^256 - 1) with
    | .done i, .done j, .done k, .done l, .fail, .fail =>
      i.values == [12] && j.values == [312] && k.state.value == 14 &&
        l.state.value == 12 && l.values == [1]
    | _, _, _, _, _, _ => false
  | _ => false

/-- error: wrong argument count for internal transition -/
#guard_msgs in
contract BadBind (s, msg) {
  state value : UInt
  internal price(n) : UInt => do return n
  external write() => do
    let amount ← price()
    update s { value = amount }
}

/-- error: expected UInt for internal result -/
#guard_msgs in
contract BadType (s, msg) {
  state value : UInt
  internal first() : uint256 => do return 1
}

/-- error: expected an internal returning UInt -/
#guard_msgs in
contract BadReturn (s, msg) {
  state value : UInt
  internal clear() => update s { value = 0 }
  view current() : uint256 => clear()
}

/-- error: unknown internal transition -/
#guard_msgs in
contract OutOfOrder (s, msg) {
  state value : UInt
  internal first() : UInt => second()
  internal second() : UInt => do return 0
}

/-- error: duplicate parameter or shadowed contract binding -/
#guard_msgs in
contract BadFrame (s, msg) {
  state value : UInt
  internal price(msg) : UInt => do return msg
}
