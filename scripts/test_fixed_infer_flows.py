"""Flow inference from trusted client source, checked independently against existing rules."""
from dataclasses import replace
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import fixed_project as project
from fixed_infer_flows import suggest
from test_fixed_infer_product import swap

EXAMPLES = project.views.fixed.ROOT / "examples/fixed"


class InferFlows(unittest.TestCase):
    slots = ["supply", "cash", "", "asset"]

    def test_complete_or_fail(self):
        properties = suggest([swap()], self.slots, "shares")
        self.assertTrue(properties.complete_flows)
        self.assertEqual(properties.products, (("swap", "asset", "cash", "73", "80"),))
        self.assertEqual(properties.tokens, ("cash", "asset"))
        self.assertEqual(properties.distinct, (("cash", "asset"),))
        properties = suggest([swap()], self.slots, "shares", fields=["asset", "cash"],
                             distinct=[("cash", "asset")])
        self.assertEqual(properties.distinct, ())
        self.assertEqual(properties.tokens, ("asset", "cash"))
        with self.assertRaisesRegex(ValueError, "no external payment"):
            suggest([], self.slots, "shares")
        with self.assertRaisesRegex(ValueError, "every --peer field"):
            suggest([swap()], self.slots, "shares", fields=["cash"])
        with self.assertRaisesRegex(ValueError, "unique economic rule for other"):
            suggest([swap(), dict(swap(), name="other", following=[])], self.slots, "shares")
        with self.assertRaises(ValueError):
            suggest([swap(), swap()], self.slots, "shares")

    def test_manifest(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "manifest.json"
            for spec in ({}, {"infer": 1}, {"infer": "yes"}, {"infer": False}, {"infer": True, "fee": 1}):
                path.write_text(json.dumps(dict(client="Client.lean", providers="Token.lean", rules=spec)))
                with self.assertRaisesRegex(ValueError, "infer=true"):
                    project.read(path)

    def test_quote_direction(self):
        def read(slot):
            return dict(target=slot, method="balanceOf", tag=0x70A08231, args=["self"])
        quote = dict(read(3), name="price", types=["uint256"], following=[read(1)])
        inferred = suggest([swap()], self.slots, "shares", remotes=[quote])
        self.assertEqual(inferred.quotes, (("price", "swap", "asset", "cash", "73", "80"),))
        for malformed in (dict(quote, target=1), dict(quote, args=["sender"]),
                          dict(quote, tag=0), dict(quote, types=["address"]),
                          dict(quote, following=[]), dict(quote, target=1, following=[read(3)])):
            with self.assertRaisesRegex(ValueError, "unique exchange"):
                suggest([swap()], self.slots, "shares", remotes=[malformed])
        with self.assertRaisesRegex(ValueError, "unique exchange"):
            suggest([swap(), dict(swap(), name="other")], self.slots, "shares", remotes=[quote])

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_projects(self):
        for name in ("Pool", "Market"):
            with self.subTest(name=name):
                explicit = project.read(EXAMPLES / f"{name}.json")
                plan = project.read(EXAMPLES / f"{name}Inferred.json")
                self.assertEqual(explicit.rules, replace(plan.rules, complete_flows=False, quotes=()))
                self.assertEqual(plan.rules.quotes, tuple((f"quote{side}", *p)
                                                        for side, p in zip("XY", explicit.rules.products, strict=True)))
                self.assertEqual(plan.roles, explicit.roles)
                self.assertEqual(plan.indices, explicit.indices)
                self.assertIn("flowCoverage", project.obligations(plan.rules, None, None))
                self.assertNotIn("flowCoverage", project.obligations(explicit.rules, None, None))
                path = plan.paths[0]
                source = project.views._prelude(path.stem, path.read_text())
                for text, namespace in ((source + " ", path.stem), (source, "Other")):
                    with self.assertRaisesRegex(ValueError, "source changed"):
                        plan.proposal.load(text, namespace)
                plan.proposal.load(source, path.stem)[-1].clear()
                self.assertEqual(len(plan.proposal.load(source, path.stem)[-1]), 5)


if __name__ == "__main__":
    unittest.main()
