"""Regression tests for the verifier's Stable statement inventory."""
import re
import unittest

import stable_closure as closure
from stable_proof import roots


class Inventory(unittest.TestCase):
    def test_approved_theorems(self):
        template = (closure.ROOT / "trusted/StableClosure.lean.in").read_text()
        names = re.findall(r"``(Hence\.[a-zA-Z.]+)", template.split("for name in roots")[0])
        self.assertEqual(sorted(names), sorted(roots(object()) + ["Hence.Stable.requested"]))

    def test_fail_closed(self):
        policy = ["Hence.A", "StableLink"]
        roots = ["Hence.claim"]
        expected = "ROOT Hence.claim\nDEF StableLink p\nDEF Hence.A a\nDEF Hence.A b\n"
        self.assertEqual(closure.validate(expected, roots, policy), (2, 3))
        for changed in (expected + "DEF Surprise.M p\n", expected.replace("DEF StableLink p", ""),
                        expected + "ROOT Hence.claim\n", expected.replace("Hence.claim", "Hence.weaker"), ""):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                closure.validate(changed, roots, policy)


if __name__ == "__main__":
    unittest.main()
