"""Check generated liquidity rules on renamed and mutated methods with the real Lean tactic."""
import fixed_liquidity_rule
import lake_build


FIELDS = ("reserveA", "reserveB", "tickets", "issued")
ADD = ("add", "joinPool", *FIELDS)
REMOVE = ("remove", "leavePool", *FIELDS)
ABI = [dict(type="function", name=name, stateMutability="nonpayable",
            inputs=[dict(type="uint256")] * 3, outputs=[])
       for name in ("supply", "launch", "joinPool", "leavePool")]


def check(namespace, source, *rules, reject=()):
    checks = []
    for row in (*rules, *reject):
        _, method, *_ = row
        claim, _, lemma = next(fixed_liquidity_rule.obligations([row], ABI, "ReservePool", "boot", "code"))
        _, goal = lemma.split("theorem liquidity0 : ", 1)
        goal = goal.split(" := by", 1)[0]
        assert method in claim
        if row not in reject:
            checks.append(lemma.replace("liquidity0", "rule" + method))
        else:
            # Require a well-typed goal. A parser error cannot count as rejection.
            checks.append(f"""
example : {goal} ∨ True := by
  fail_if_success (left; verify_liquidity ReservePool.methods; done)
  exact Or.inr True.intro
""")
    return f"""
namespace FormalEVM.{namespace}
{source}
open IR.Auto IR.Auto.Batch
#guard ReservePool.methods[2].header.name == "joinPool"
#guard ReservePool.methods[3].header.name == "leavePool"
{"".join(checks)}
end FormalEVM.{namespace}
"""


def regression():
    text = (lake_build.ROOT / "examples/fixed/LiquidityMarket.lean").read_text()
    imports, body = text.split("open FormalEVM", 1)
    body = "open FormalEVM" + body
    for old, new in zip(("LiquidityMarket", "addLiquidity", "removeLiquidity", "coinX", "coinY", "shares", "supply"),
                        ("ReservePool", "joinPool", "leavePool", *FIELDS), strict=True):
        if old not in body:
            raise AssertionError(f"missing {old} in LiquidityMarket fixture")
        body = body.replace(old, new)
    wrong_y = body.replace("checkedMin (minted * y ≤ ay * s.issued)", "checkedMax (ay * s.issued ≤ minted * y)")
    wrong_x = body.replace("checkedMax (ax * s.issued ≤ burned * x)", "checkedMin (burned * x ≤ ax * s.issued)")
    supply = body.replace("issued -= burned", "issued = burned")
    weak = body.replace("ay ≤ maxY", "ay ≤ maxY + 1")
    if body in (wrong_y, wrong_x, supply, weak):
        raise AssertionError("LiquidityMarket fixture no longer matches the mutations")
    return ("import FormalEVM.IR.Auto.Batch.RoleLiquidity\n" + imports +
            "set_option maxHeartbeats 3000000\nset_option maxRecDepth 12000\n" +
            check("Renamed", body, ADD, REMOVE,
                  reject=(("remove", ADD[1], *FIELDS), ("remove", REMOVE[1], *FIELDS[1::-1], *FIELDS[2:]))) +
            check("FloorPayment", wrong_y, reject=(ADD,)) +
            check("CeilPayout", wrong_x, reject=(REMOVE,)) +
            check("WrongSupply", supply, reject=(REMOVE,)) +
            check("WeakLimit", weak, reject=(ADD,)))


if __name__ == "__main__":
    lake_build.build("FormalEVM.IR.Auto.Batch.RoleLiquidity", "FormalEVM.DSL.Fixed.Contract",
                     "FormalEVM.DSL.Fixed.Peer", "FormalEVM.DSL.Fixed.CheckedMax")
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   check=True, input=regression(), text=True)
    print("Verified renamed liquidity methods. Rejected wrong side, reversed roles, both rounding "
          "mutations, a changed counter and a weaker maximum.")
