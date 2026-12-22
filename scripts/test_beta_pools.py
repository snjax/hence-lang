"""Exercise Stable scheduling, relocation and failure reporting without invoking Lean."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import beta_pools as pools


class Matrix(unittest.TestCase):
    def setUp(self):
        self.out = Path(self.enterContext(TemporaryDirectory()))
        self.calls = []
        self.clock = 0
        self.reject = set()

    def preflight(self, stage, rows, *_):
        for row in rows.values():
            row[stage] = dict(status="passed")

    def command(self, folder, stage, script, *args):
        case = folder.name
        self.calls.append((case, stage))
        self.clock += dict(build=1, proof=2, replay=5, execution=3)[stage]
        source = (folder / "approved.hence").read_bytes()
        image = b"\x00"
        if stage == "build":
            return json.dumps(dict(profile="Stable", project_sha256=pools.release.sha(source),
                                   sha256={"stable.runtime": pools.release.sha(image)}))
        if stage == "proof":
            if (case, stage) in self.reject:
                raise SystemExit("proof rejected")
            pools.release.write_linked(args[-1], {
                "manifest.json": b'{"axioms":{},"modules":["StableLink"],"toolchain":"test"}',
                "lakefile.toml": pools.pool_project.PORTABLE, "StableLink.lean": b"",
                "project.hence": source, "stable.runtime.hex": b"0x00\n"})
            return ""
        snapshot = args[-1]
        self.assertEqual(snapshot.name, "relocated")
        self.assertEqual((snapshot / "project.hence").read_bytes(), source)
        if stage == "replay":
            self.assertEqual((script, args[0]), ("hence", "verify"))
            if (case, stage) in self.reject:
                (snapshot / "stable.runtime.hex").write_bytes(b"0x01\n")
            return ""
        self.assertEqual(script, "test_pool_settlement")
        return json.dumps({case: {}})

    def matrix(self, *args, status=0):
        self.calls.clear()
        with patch.dict(os.environ), patch("sys.argv", ["beta_pools", "--out", str(self.out), *args]), \
                patch.object(pools, "preflight", self.preflight), patch.object(pools, "command", self.command), \
                patch.object(pools, "monotonic", lambda: self.clock), \
                patch.object(pools.subprocess, "check_output", side_effect=["test", ""]), \
                redirect_stdout(StringIO()) as output, redirect_stderr(StringIO()):
            self.assertEqual(pools.main(), status)
        report = json.loads((self.out / "report.json").read_bytes())
        self.assertEqual(report, json.loads(output.getvalue()))
        return report

    def test_same_case_replay(self):
        pair = ("--only", "fee", "admin")
        report = self.matrix("--full", *pair)
        self.assertEqual(self.calls, [("fee", "build"), ("admin", "build"),
                                     ("fee", "proof"), ("fee", "replay"),
                                     ("admin", "proof"), ("admin", "replay"),
                                     ("fee", "execution"), ("admin", "execution")])
        self.assertEqual(report["stages"], list(pools.STAGES))
        self.assertEqual(report["seconds"]["proof"], 4)
        self.assertEqual(report["seconds"]["replay"], 10)
        for stage in pools.STAGES:
            self.assertEqual(report["counts"][stage]["passed"], 2)
        report = self.matrix("--replay", *pair)
        self.assertEqual(self.calls, [("fee", "replay"), ("admin", "replay"),
                                     ("fee", "execution"), ("admin", "execution")])
        self.assertEqual(report["counts"]["proof"]["unrequested"], 2)

    def test_default_stops_at_preflight(self):
        report = self.matrix()
        self.assertEqual(report["stages"], ["parse", "preflight"])
        self.assertEqual(report["counts"]["preflight"]["passed"], len(pools.CASES))
        self.assertEqual(self.calls, [])

    def test_failure_blocks_only_affected_successors(self):
        self.reject = {("fee", "proof"), ("admin", "replay")}
        report = self.matrix("--full", "--only", "fee", "admin", "curve", status=1)
        self.assertNotIn(("fee", "replay"), self.calls)
        self.assertIn("package changed during replay", report["cases"]["admin"]["replay"]["message"])
        self.assertEqual(report["counts"]["replay"], dict(passed=1, failed=1, blocked=1, unrequested=0))
        self.assertEqual(report["counts"]["execution"]["blocked"], 2)
        self.assertEqual(report["cases"]["curve"]["execution"]["status"], "passed")
        self.assertEqual(report["seconds"]["proof"], 6)
        self.assertEqual(report["seconds"]["replay"], 10)


if __name__ == "__main__":
    unittest.main()
