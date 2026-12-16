"""Check pair-table stability against SharePool and arbitrary external replies."""
import lake_build


IMPORTS = ("FormalEVM.IR.Auto.Batch.PairInvariant", "FormalEVM.IR.Auto.Batch.AddressLayout",
           "FormalEVM.IR.Auto.ActionTable")

CHECKS = """
namespace TestPairInvariant
open IR.Auto IR.Auto.Batch
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

def pairBase := pair_field _root_.SharePool.State
#guard SharePool.methods.map (·.header.name) ==
  ["balanceOf", "totalShares", "allowance", "transfer", "approve", "transferFrom", "seed",
   "addLiquidity", "removeLiquidity", "quoteX", "quoteY", "sellX", "sellY"]

theorem keep : PairInvariant.Preserves pairBase
    (FrameProof.pick _root_.SharePool.methods [0,1,2,3,6,7,8,9,10,11,12]) := by
  verify_pair_unchanged pairBase

theorem word : Stable (fun a => ∀ x y, pairBase a x y < 2^256) _root_.SharePool.methods := by
  verify_pair_bounds pairBase

-- Use fully elaborated goals. Invalid syntax or an absent method cannot
-- satisfy these checks for a rejected frame condition.
example : PairInvariant.Preserves pairBase (FrameProof.pick SharePool.methods [4]) ∨ True := by
  fail_if_success (left; verify_pair_unchanged pairBase; done)
  exact Or.inr True.intro

example : PairInvariant.Preserves pairBase (FrameProof.pick SharePool.methods [5]) ∨ True := by
  fail_if_success (left; verify_pair_unchanged pairBase; done)
  exact Or.inr True.intro

-- One possible reply suffices to invalidate preservation. The assigned
-- amount still fits a word on all paths.
def conditional : List (Endpoint SharePool.State) := api (s, msg) {
  external refresh() => do
    let n ← readFrom s.coinX Asset.balanceOf(msg.self)
    if n = 17 then
      update s { limits[msg.sender, msg.self] = n }
    else unchanged s
}

example : Stable (fun a => ∀ x y, pairBase a x y < 2^256) conditional := by
  verify_pair_bounds pairBase

example : PairInvariant.Preserves pairBase conditional ∨ True := by
  fail_if_success (left; verify_pair_unchanged pairBase; done)
  exact Or.inr True.intro

def wide : List (Endpoint SharePool.State) := api (s, msg) {
  external assign(n : uint256) => update s { limits[msg.sender, msg.self] = n + 1 }
}
example : Stable (fun a => ∀ x y, pairBase a x y < 2^256) wide ∨ True := by
  fail_if_success (left; verify_pair_bounds pairBase; done)
  exact Or.inr True.intro

#print axioms keep
#print axioms word
end TestPairInvariant
"""


def regression():
    source = (lake_build.ROOT / "examples/fixed/SharePool.lean").read_text()
    return "".join(f"import {module}\n" for module in IMPORTS) + source + "\n" + CHECKS


if __name__ == "__main__":
    lake_build.build(*IMPORTS, "FormalEVM.DSL.Fixed.CheckedMax", "FormalEVM.DSL.Fixed.Balances",
                     "FormalEVM.DSL.Fixed.Peer")
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   check=True, input=regression(), text=True)
