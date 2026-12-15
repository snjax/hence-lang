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

def swapped := fixed_post Rotate.State from "result.a == b && result.b == a"
def transferred := fixed_post Rotate.State from "a >= result.a && result.a + result.b == 42"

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

end TestFixedPost
