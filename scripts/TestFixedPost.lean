import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Post
import FormalEVM.DSL.Fixed.PostExpr

open FormalEVM DSL.Fixed DSL.Fixed.Concise
namespace TestFixedPost

contract Rotate (s, _msg) {
  state a, b : Nat
  invariant s.a + s.b = 42
  view current() : uint256 => s.a
  external swap() => update s { a = s.b, b = s.a }
  external move(n : uint256) => update s { a -= n, b += n }
}

def swapped := Post.onState <| fixed_post Rotate.State from "result.a == b && result.b == a"
def transferred := Post.onState <| fixed_post Rotate.State from "a >= result.a && result.a + result.b == 42"

theorem rotate : Post.Claim Rotate.invariant Rotate.methods "swap" swapped := by
  verify_fixed_post with [Rotate.invariant, swapped] finish omega

theorem debit : Post.Claim Rotate.invariant Rotate.methods "move" transferred := by
  verify_fixed_post with [Rotate.invariant, transferred] finish omega

theorem query : Post.Claim Rotate.invariant Rotate.methods "current" transferred := by
  verify_fixed_post with [Rotate.invariant, transferred] finish omega

#guard_msgs (drop info) in
#check_failure (show Post.Claim Rotate.invariant Rotate.methods "move" swapped from by
  verify_fixed_post with [Rotate.invariant, swapped] finish omega)

#guard_msgs (drop info) in
#check_failure (show Post.Claim Rotate.invariant Rotate.methods "swAp" swapped from by
  verify_fixed_post with [Rotate.invariant, swapped] finish omega)

def duplicates := Rotate.methods ++ Rotate.methods

#guard_msgs (drop info) in
#check_failure (show Post.Claim Rotate.invariant duplicates "swap" swapped from by
  verify_fixed_post with [Rotate.invariant, swapped] finish omega)

def exactDebit := fixed_call_post Rotate.State using Rotate.methods "move" from
  "result.a + args.n == a && result.b == b + args.n"

example : exactDebit = fun s _ xs t =>
    t.a + PostExpr.word xs 0 = s.a ∧ t.b = s.b + PostExpr.word xs 0 := rfl
example : Post.Claim Rotate.invariant Rotate.methods "move" exactDebit := by
  verify_fixed_post with [Rotate.invariant, exactDebit] finish omega

contract Market (s, _msg) {
  state owner, x, y : Nat
  external swap(dx : uint256, minY : uint256) => do
    require (s.owner = _msg.sender ∧ minY ≤ dx)
    update s { x += dx, y -= dx }
  external remember(path : uint256[2], who : address) =>
    update s { owner = who, x = path[0] }
}

def trade := fixed_call_post Market.State using Market.methods "swap" from
  "owner == msg.sender && x + args.dx == result.x && result.y + args.minY <= y"
example : trade = fun s c xs t =>
    s.owner = c.sender ∧ s.x + PostExpr.word xs 0 = t.x ∧ t.y + PostExpr.word xs 1 ≤ s.y := rfl
example : Post.Claim (fun _ => True) Market.methods "swap" trade := by
  verify_fixed_post with [trade] finish omega

def saved := fixed_call_post Market.State using Market.methods "remember" from
  "result.owner == args.who"
example : saved = fun _ _ xs t => t.owner = PostExpr.word xs 2 := rfl
example : Post.Claim (fun _ => True) Market.methods "remember" saved := by
  verify_fixed_post with [saved] finish omega

def overpaid := fixed_call_post Market.State using Market.methods "swap" from
  "result.y + args.minY < y"
#guard_msgs (drop info) in
#check_failure (show Post.Claim (fun _ => True) Market.methods "swap" overpaid from by
  verify_fixed_post with [overpaid] finish omega)

def account := fixed_call_post Market.State using Market.methods "swap" from
  "msg.self == msg.sender"
example : account = fun _ c _ _ => c.self = c.sender := rfl
#guard_msgs (drop info) in
#check_failure (show Post.Claim (fun _ => True) Market.methods "swap" account from by
  verify_fixed_post with [account] finish omega)


example : True := by
  fail_if_success let _q := fixed_call_post Market.State using Market.methods "swap" from "x == args.who"
  fail_if_success let _q := fixed_call_post Market.State using Market.methods "swap" from "x == args.dx1"
  fail_if_success let _q := fixed_call_post Market.State using Market.methods "remember" from "x == args.path"
  fail_if_success let _q := fixed_call_post Market.State using Market.methods "swap" from "x == msg.origin"
  fail_if_success let _q := fixed_call_post Market.State using Market.methods "swAp" from "x == x"
  fail_if_success let _q := fixed_call_post Rotate.State using duplicates "move" from "a == args.n"
  trivial

end TestFixedPost
