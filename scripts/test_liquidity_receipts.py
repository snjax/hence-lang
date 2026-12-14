"""Kernel integration tests. Run separately from the lightweight format tests."""
import copy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import liquidity_trace as trace


class Receipts(unittest.TestCase):
    def test_kernel(self):
        fixture = json.loads((trace.ROOT / "examples/liquidity/traders.json").read_text())
        # Keep the integration test small. This call runs out of gas at the pool.
        call = next(c for c in fixture["calls"] if c.get("gas") == 100)
        doc = {"creator": fixture["creator"], "calls": [call]}
        self.assertEqual(call["expect"], "exception")
        trace.WORK.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=trace.WORK) as tmp:
            root = Path(tmp)
            _, rows = trace.prove(doc, root, receipts=True)
            self.assertEqual((rows[0]["exit"], rows[0]["gasLeft"]), ("exception", 0))

            def reject(request, report, assertion):
                # Bypass Python's comparison altogether. Lean has to reject the
                # actual proposition, so import errors or timeouts cannot pass.
                proof = root / "Tampered.lean"
                proof.write_text(trace.receipts_source(request, report))
                env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, str(trace.ROOT / ".lake/build/lib/lean")]))
                p = subprocess.run(["lean", "--trust=0", f"--root={tmp}", proof], cwd=trace.ROOT,
                                   env=env, text=True, capture_output=True)
                log = p.stdout + p.stderr
                self.assertNotEqual(p.returncode, 0, log)
                self.assertIn("Tactic `decide` proved that the proposition", log)
                self.assertIn(assertion, log)
                self.assertIn("is false", log)

            # An empty revert is observably different from an exceptional halt.
            wrong = copy.deepcopy(doc)
            wrong["calls"][0]["expect"] = "revert"
            reject(wrong, rows, "answers reported = expects reported")

            # Even changing the report to match the false assertion cannot
            # establish that the interpreter actually produced those bytes.
            forged = copy.deepcopy(rows)
            forged[0]["exit"] = "reverted"
            reject(wrong, forged, "some reported")


if __name__ == "__main__":
    unittest.main()
