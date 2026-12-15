import FormalEVM.IR.Auto.InferSeries

namespace TestInferSeriesRows
open FormalEVM DSL.Fixed IR.Auto
open scoped DSL.Fixed

structure Book where
  operator : Nat
  left : Nat
  right : Nat
  a : Nat
  b : Nat

def slots (s : Book) := [s.operator, s.left, s.right, s.a, s.b]
def moved (s : Book) := [s.a, s.b, s.left, s.right, s.operator]

def observe (peer who : Nat) := readWord peer "score" [who]

def pay (peer who n : Nat) (empty := true) (acceptZero := false) : Flow Unit :=
  .call ⟨peer, ⟨"award",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩, [who,n]⟩ fun
    | .returned [1] => .done ()
    | .returned [] => if empty then .done () else .fail
    | other => if acceptZero then
        match other with
        | .returned [0] => .done ()
        | _ => .fail
      else .fail

def methods : List (Endpoint Book) := api (s, msg) {
  external settle() => do
    require (msg.sender = s.operator)
    let y ← observe s.right msg.self
    let n ← DSL.Checked.sub y s.b
    if n > 0 then pay s.right msg.sender n
    pure {state := s}
  view localOnly() : uint256 => s.a
  external capture() => do
    require (msg.sender = s.operator)
    let y ← observe s.right msg.self
    let x ← observe s.left msg.self
    pure {state := {s with a := x, b := y}}
  view delta(i : uint256) : uint256 => do
    require (i < 2)
    let x ← observe (if i == 0 then s.left else s.right) msg.self
    return ← DSL.Checked.sub x (if i == 0 then s.a else s.b)
  external refresh() => do
    require (msg.sender = s.operator)
    let x ← observe s.left msg.self
    pure {state := {s with a := x}}
}

def rows := infer_series_rows methods using slots
def backwards := infer_series_rows methods.reverse using moved
#guard rows.indices .view == [3]
#guard rows.indices .commit == [2,4]
#guard rows.indices .payout == [0]
#guard rows.plans.map (·.name) == ["delta","capture","refresh","settle"]
#guard backwards.indices .view == [1]
#guard backwards.indices .commit == [0,2]
#guard backwards.indices .payout == [4]
#guard backwards.plans.map (·.name) == ["delta","refresh","capture","settle"]
#guard backwards.plans.map (·.pairs) == [[(2,0),(3,1)],[(2,0)],[(3,1),(2,0)],[(3,1)]]
#guard backwards.plans.map (·.owner) == [none,some 4,some 4,some 4]
#guard (infer_series_rows (methods.take 0) using slots).entries.isEmpty

def loose (peer who : Nat) : Flow Nat :=
  .call ⟨peer, ⟨"score",[.scalar .address],[.scalar .uint],true⟩, [who]⟩ fun
    | .returned [x] => .done x
    | _ => .fail

-- The same helpers and signatures do not suffice. Reject a missing empty
-- acknowledgment, acceptance of false, and changes beside the payout.
def invalid : List (Endpoint Book) := api (s, msg) {
  external strictOnly() => do
    require (msg.sender = s.operator)
    let y ← observe s.right msg.self
    let n ← DSL.Checked.sub y s.b
    if n > 0 then pay s.right msg.sender n false
    pure {state := s}
  external falseAck() => do
    require (msg.sender = s.operator)
    let y ← observe s.right msg.self
    let n ← DSL.Checked.sub y s.b
    if n > 0 then pay s.right msg.sender n true true
    pure {state := s}
  external alsoWrite() => do
    require (msg.sender = s.operator)
    let y ← observe s.right msg.self
    let n ← DSL.Checked.sub y s.b
    if n > 0 then pay s.right msg.sender n
    pure {state := {s with b := y}}
  external dropReply() => do
    require (msg.sender = s.operator)
    let _ ← observe s.right msg.self
    pure {state := s}
  view unchecked(k : uint256) : uint256 => do
    require (k < 2)
    let x ← loose (if k == 0 then s.left else s.right) msg.self
    return ← DSL.Checked.sub x (if k == 0 then s.a else s.b)
}

#guard (infer_series_rows invalid using slots).entries.isEmpty
#check_failure (infer_series invalid selecting [0] using slots)
#check_failure (infer_series invalid selecting [1] using slots)
#check_failure (infer_series invalid selecting [2] using slots)
#check_failure (infer_series invalid selecting [3] using slots)
#check_failure (infer_series invalid selecting [4] using slots)
#guard (infer_series_rows (invalid ++ methods) using slots).plans.map (·.name) == rows.plans.map (·.name)

end TestInferSeriesRows
