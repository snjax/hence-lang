"""Fail fast on disputed token rules, without trusting inference or caching proofs."""

from dataclasses import dataclass

import fixed_infer_liquidity
import fixed_infer_product
import fixed_liquidity_rule
import fixed_product
import fixed_views as views


@dataclass(frozen=True)
class RuleProbe:
    """A proposal for generate_package that can reject edits before compilation."""

    tokens: tuple
    products: tuple
    liquidity: tuple

    def load(self, source, namespace):
        result, (slots, account) = views.propose(source, namespace, flow_names=True)
        abi, calls = result[4], result[-1]
        # Hints only schedule extra work. An absent or matching hint never
        # discharges a rule. Certification still replays every obligation.
        exchanges = {row["name"]: hint for row in calls if (hint := fixed_infer_product.infer(row, slots))}
        pools = {row["name"]: hint for row in calls
                 if (hint := fixed_infer_liquidity.infer(row, slots, account))}
        products = [p for p in self.products if p[0] in exchanges and tuple(p) != exchanges[p[0]]]
        liquidity = [p for p in self.liquidity if p[1] in pools and tuple(p) != pools[p[1]]]
        if products or liquidity:
            trial = self.trial(source, namespace, abi, products, liquidity)
            try:
                views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=trial)
            except RuntimeError as err:
                raise RuntimeError(f"Fixed rule preflight failed before bytecode generation:\n{err}") from err
        return result

    def trial(self, source, namespace, abi, products, liquidity):
        # Replay the same verify_product / verify_shares / ... proof terms.
        # The routing premise of ProductRule is parametric in the bytecode.
        client = "_root_." + namespace
        modules = (fixed_product.MODULES if products else ()) + fixed_liquidity_rule.modules(liquidity)
        imports = "".join(f"import FormalEVM.{m}\n" for m in modules)
        lemmas = []
        for rows, engine in ((products, fixed_product), (liquidity, fixed_liquidity_rule)):
            for _, _, proof in engine.obligations(rows, abi, client, None, None, base="candidate"):
                lemmas.append(proof)
        setup = ""
        if products:
            setup = f"""
structure Candidate where
  code : Bytes
  router : IR.Bucket.Plan
  groups : List (Coverage.Group {client}.State)
  slots : {client}.State → List Nat
  events : List Event
variable (candidate : Candidate)
def targets (s : {client}.State) : List Nat := [{", ".join("s." + t for t in self.tokens)}]
def images := [{", ".join("Token.code" for _ in self.tokens)}]
"""
        return imports + source + f"""
namespace FormalEVM.RuleProbe
open EVM IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
{setup}{"".join(lemmas)}
end FormalEVM.RuleProbe
"""
