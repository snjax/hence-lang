"""Check pair-table stability against SharePool and arbitrary external replies."""
import lake_build


IMPORTS = ("FormalEVM.IR.Auto.Batch.PairInvariant", "FormalEVM.IR.Auto.Batch.AddressLayout",
           "FormalEVM.IR.Auto.Batch.PairProxyWidth", "FormalEVM.IR.Auto.Batch.LocalSeries",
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

namespace TestGuardedPair
open IR.Auto IR.Auto.Batch IR.Auto.Batch.PairProxy
set_option maxHeartbeats 8000000

def pairBase := pair_field _root_.Token.State
#guard Token.methods.map (·.header.name) ==
  ["totalSupply", "balanceOf", "allowance", "transfer", "approve", "transferFrom"]

example : Stable (fun a => ∀ x y, pairBase a x y < 2^256) _root_.Token.methods := by
  verify_pair_bounds pairBase
example : PairInvariant.Preserves pairBase (FrameProof.pick _root_.Token.methods [0,1,3]) := by
  verify_pair_unchanged pairBase
example : PairInvariant.Preserves pairBase (FrameProof.pick _root_.Token.methods [5]) ∨ True := by
  fail_if_success (left; verify_pair_unchanged pairBase; done)
  exact Or.inr True.intro
example (groups : List (Coverage.Group _root_.Token.State)) :
    Coverage.NoPeers _root_.Token.methods groups := by
  verify_no_peers _root_.Token.methods

-- The two typed guards can return 100 bytes even when a successful
-- transferFrom returns just one word. Both proxy limits must see this.
example : ReplyBound (FrameProof.pick _root_.Token.methods [5]) 100 := by verify_reply_bound
example : Replies (FrameProof.pick _root_.Token.methods [5]) ∨ True := by
  fail_if_success (left; verify_proxy_replies; done)
  exact Or.inr True.intro
end TestGuardedPair
"""


def regression():
    source = (lake_build.ROOT / "examples/fixed/SharePool.lean").read_text()
    token = (lake_build.ROOT / "examples/fixed/Token.lean").read_text()
    token = token[token.index("contract Token"):]
    token = token.replace("  constructor", """  error Denied(address, uint256, uint256)
  error Insufficient(address, uint256, uint256)
  constructor""")
    for owner in ("msg.sender", "owner"):
        update = f"    update s {{ balances[{owner}] -= n"
        assert token.count("=>\n" + update) == 1
        guards = (f"    require (n ≤ s.balances {owner}) else "
                  f"Insufficient({owner}, s.balances {owner}, n)\n")
        if owner == "owner":
            guards = ("    require (n ≤ s.limits owner msg.sender) else "
                      "Denied(msg.sender, s.limits owner msg.sender, n)\n" + guards)
        token = token.replace("=>\n" + update, "=> do\n" + guards + update)
    return "".join(f"import {module}\n" for module in IMPORTS) + source + "\n" + token + "\n" + CHECKS


if __name__ == "__main__":
    lake_build.build(*IMPORTS, "FormalEVM.DSL.Fixed.CheckedMax", "FormalEVM.DSL.Fixed.Balances",
                     "FormalEVM.DSL.Fixed.Peer")
    lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin",
                   check=True, input=regression(), text=True)
