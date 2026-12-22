"""Check both exit paths of the local CI runner without compiling a contract."""
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

import beta_ci


class Evidence(unittest.TestCase):
    def test_exit_and_rerun(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            good = [sys.executable, "-c", "print('ok')"]
            bad = [sys.executable, "-c", "import sys; print('denied', file=sys.stderr); sys.exit(3)"]
            beta_ci.run("sample", [good], out)
            result = out / "sample.json"
            self.assertEqual(json.loads(result.read_text())["status"], "passed")
            with self.assertRaises(SystemExit) as error:
                beta_ci.run("sample", [good, bad, good], out)
            self.assertEqual(error.exception.code, 3)
            report = json.loads(result.read_text())
            self.assertEqual(report["status"], "failed")
            success, failure, pending = report["stages"]
            self.assertEqual(success["status"], "passed")
            self.assertEqual(failure["status"], "failed")
            self.assertEqual(pending["status"], "pending")
            log = (out / failure["log"]).read_bytes()
            self.assertEqual(log, b"denied\n")
            self.assertEqual(failure["sha256"], hashlib.sha256(log).hexdigest())

    def test_protocol_inputs(self):
        with TemporaryDirectory() as tmp:
            archive = Path(tmp) / "cli.tgz"
            report = Path(tmp) / "archive.json"
            archive.write_bytes(b"trial")
            current = dict(commit="f00", dirty=False)
            def accepted():
                return beta_ci.reviewed_archive(archive, report, current)
            self.assertFalse(accepted())
            saved = dict(suite="archive", status="passed", source=current, end=current,
                         archive=dict(name=archive.name, sha256=beta_ci.digest(archive)))
            report.write_text(json.dumps(saved))
            self.assertTrue(accepted())
            for change in (dict(status="failed"), dict(end=dict(current, dirty=True)),
                           dict(source=dict(current, commit="abc")), dict(suite="engine")):
                report.write_text(json.dumps(saved | change))
                self.assertFalse(accepted())
            report.write_text(json.dumps(saved))
            archive.write_bytes(b"replacement")
            self.assertFalse(accepted())

    def test_archive_replacement(self):
        with TemporaryDirectory() as tmp:
            archive = Path(tmp) / "cli.tgz"
            write = [sys.executable, "-c", "import sys; open(sys.argv[1], 'w').write(sys.argv[2])", str(archive)]
            with self.assertRaisesRegex(SystemExit, "Archive changed"):
                beta_ci.run("archive", [[*write, "original"], [*write, "other"]], Path(tmp), archive)
            report = json.loads((Path(tmp) / "archive.json").read_text())
            self.assertEqual(report["status"], "failed")
            self.assertEqual(report["archive"]["sha256"], hashlib.sha256(b"original").hexdigest())


if __name__ == "__main__":
    unittest.main()
