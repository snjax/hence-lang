"""Replay local flow rules and check their storage consequences at distinct token layouts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import lake_build
import test_fixed_pair_flows as flows


# Bind the two providers to the offsets of Token and FixedCredits. Swapping
# even one offset or the direction of a trade must invalidate the result.
LAYOUTS = """
import FormalEVM.IR.Auto.Batch.PairExchange
import FormalEVM.IR.Auto.Batch.PairReserve
namespace FormalEVM.IR.Auto.Batch.Asset
open World.Execution DSL.Fixed Timed
variable {σ : Type} {s b : σ} {x y supply : σ → Nat} {book : σ → Nat → Nat}
    {f : World.Frame} {tr : Transcript} {opening closing : State} {X Y : World.Address}
    (hx : x s = X.val) (hy : y s = Y.val) (separate : X ≠ Y) (user : f.sender ≠ f.owner)
    (left : Recorded 1 opening closing f.owner X tr)
    (right : Recorded 2 opening closing f.owner Y tr)

include hx hy separate left right
example (rule : ExchangeFlow x y 997 1000 s f tr b) :
    ExchangeResult 997 1000 f X Y 1 2 opening closing := by
  fail_if_success exact exchangeResult rule hx hy separate right left
  exact exchangeResult rule hx hy separate left right

example (rule : ExchangeFlow y x 997 1000 s f tr b) :
    ExchangeResult 997 1000 f Y X 2 1 opening closing := by
  fail_if_success exact exchangeResult rule hy hx separate.symm left right
  exact exchangeResult rule hy hx separate.symm right left

include user
example (rule : SeedFlow x y book supply s f tr b) :
    Used X tr ∧ Used Y tr ∧ SeedResult x y book supply s f tr b X Y 1 2 opening closing := by
  have used := seedUsed rule hx hy
  exact ⟨used.1,used.2,seedResult rule hx hy separate user left right⟩

example {side : LiquiditySide} (rule : SharesFlow side x y book supply s f tr b) :
    Used X tr ∧ Used Y tr ∧ SharesResult side x y book supply s f tr b X Y 1 2 opening closing := by
  have used := sharesUsed rule hx hy
  have result := sharesResult rule hx hy separate user left right
  fail_if_success
    have wrong : SharesResult side x y book supply s f tr b X Y 1 1 opening closing := result
  exact ⟨used.1,used.2,result⟩
end FormalEVM.IR.Auto.Batch.Asset
"""


class PairReserve(unittest.TestCase):
    def test_layouts(self):
        lake_build.build("FormalEVM.IR.Auto.Batch.PairExchange", "FormalEVM.IR.Auto.Batch.PairReserve")
        proc = lake_build.run(lake_build.ROOT, *flows.LEAN, input=LAYOUTS, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_wrong_dsl_and_roles(self):
        # Reuse the CLI fixture. Every mutant has a valid ABI and dialogue.
        # Reject specifically at the generated rule, with no other Lean errors.
        flows.PairFlows.setUpClass()
        replay = flows.PairFlows()
        expected, proof = replay.generate("--flow-rules", flows.RULES)
        replay.replay_rules(expected, proof)
        for before, after, failure in (
            ("checkedMin (minted * y ≤ ay * s.supply)", "checkedMax (ay * s.supply ≤ minted * y)",
             "liquidity add addLiquidity"),
            ("ax ≤ maxX ∧ ay ≤ maxY", "ax ≤ maxY ∧ ay ≤ maxX", "liquidity add addLiquidity"),
            ("minX ≤ ax ∧ minY ≤ ay", "minY ≤ ax ∧ minX ≤ ay", "liquidity remove removeLiquidity"),
        ):
            with self.subTest(change=after):
                self.assertEqual(expected.count(before), 1)
                replay.replay_rules(expected.replace(before, after), proof, ["could not verify " + failure])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "reversed.rules"
            path.write_text(flows.RULES.read_text().replace("sellX coinX coinY", "sellX coinY coinX")
                            .replace("addLiquidity coinX coinY", "addLiquidity coinY coinX"))
            expected, proof = replay.generate("--flow-rules", path)
            replay.replay_rules(expected, proof, ["could not verify observed product sellX coinY coinX",
                                                  "could not verify liquidity add addLiquidity coinY coinX"])


if __name__ == "__main__":
    unittest.main()
