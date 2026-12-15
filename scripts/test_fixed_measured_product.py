"""Check both observed-reserve swap directions and reject three altered rules."""
import lake_build


def rule(index, fee, *, reverse=False, reject=False):
    src, dst = (("coinX", "coinY"), ("coinY", "coinX"))[index]
    if reverse:
        src, dst = dst, src
    goal = f"""Timed.ProductRule c p MeasuredMarket.methods gs enc ev targets images
    MeasuredMarket.methods[{index}] MeasuredMarket.State.{src} MeasuredMarket.State.{dst} {fee} 1000"""
    tactic = "verify_product MeasuredMarket.methods with targets images"
    # The rule itself must elaborate even on rejection. Only a failure of
    # the same tactic to close that goal counts as a negative control.
    if reject:
        return f"""
example {{c p gs enc ev}} : {goal} ∨ True := by
  fail_if_success (left; {tactic}; done)
  exact Or.inr True.intro
"""
    return f"""
example {{c p gs enc ev}} : {goal} := by
  {tactic}
"""


def market(namespace, body, *checks):
    return f"""
namespace FormalEVM.{namespace}
{body}
open IR.Auto IR.Auto.Batch EVM
def targets (s : MeasuredMarket.State) := [s.coinX, s.coinY]
def images := [Token.code, Token.code]
#guard MeasuredMarket.methods[0].header.name == "sellX"
#guard MeasuredMarket.methods[1].header.name == "sellY"
{"".join(checks)}
end FormalEVM.{namespace}
"""


def regression():
    text = (lake_build.ROOT / "examples/fixed/MeasuredMarket.lean").read_text()
    imports, body = text.split("open FormalEVM", 1)
    body = "open FormalEVM" + body
    fee = body.replace("received * 997", "received * 995")
    weak = body.replace("minimum ≤ dy", "minimum ≤ dy + 1")
    if body in (fee, weak):
        raise AssertionError("MeasuredMarket fixture no longer matches the mutations")
    return ("import FormalEVM.IR.Auto.Batch.RoleProduct\n" + imports +
            "set_option maxHeartbeats 16000000\n" +
            market("Original", body, rule(0, 997), rule(1, 997), rule(1, 997, reverse=True, reject=True)) +
            market("NewFee", fee, rule(0, 995), rule(1, 995), rule(0, 997, reject=True)) +
            market("WeakMinimum", weak, rule(0, 997, reject=True)))


if __name__ == "__main__":
    lake_build.build("FormalEVM.IR.Auto.Batch.RoleProduct", "FormalEVM.DSL.Fixed.Contract",
                     "FormalEVM.DSL.Fixed.Peer", "FormalEVM.DSL.Fixed.CheckedMax")
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   check=True, input=regression(), text=True)
    print("Checked both swaps at 997/1000 and 995/1000. Rejected swapped roles, stale fee and weaker minimum.")
