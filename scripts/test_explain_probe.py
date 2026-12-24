"""Regression checks for the single-reader Auto explain path."""
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import auto_ambiguity as probe
import hence_alpha as hence
import lake_build

ROOT = lake_build.ROOT
SOURCE = ROOT / "examples/auto/Allocation.hence"


class ExplainProbe(unittest.TestCase):
    def test_scalar_and_replay(self):
        with TemporaryDirectory() as tmp, patch.object(probe, "search", side_effect=AssertionError):
            source = Path(tmp) / "same.hence"
            raw = SOURCE.read_bytes()
            for content, message in [
                    (raw, None),
                    (raw.replace(b"fees == 10000", b"fees <= 10000"), "fees = 0 or fees = 1"),
                    (raw.replace(b"reserved += amount", b"reserved += amount + 1"), "Impossible transition")]:
                source.write_bytes(content)
                seen = []
                info = hence.discover(source, explain=True, announce=lambda i: seen.append(i["name"]))
                self.assertEqual(seen, ["Allocation"])
                self.assertEqual(bytes(info["candidate"]["raw"]), content)
                parsed = info["candidate"]["parsed"]
                result = probe.diagnose(content, parsed, probe=info["probe"])
                if not message:
                    self.assertIsNone(result)
                    original = parsed
                else:
                    self.assertIn(message, result)
                    self.assertIsNone(probe.diagnose(raw, original, probe=info["probe"]))

    def test_profiles(self):
        # Even if a caller requests a probe, only a direct Auto scalar
        # can produce it. Exercise a parameterized constructor and both
        # ledger and indexed branches against the ordinary profile.
        for name, indexed in [("auto/Grant", False), ("ledgers/Credits", False), ("auto/Limits", True)]:
            path = ROOT / f"examples/{name}.hence"
            ordinary = hence.discover(path, explain=True, engine="auto" if indexed else None)
            info = probe.discover(path, indexed, lambda _: self.fail(name))
            self.assertNotIn("probe", info)
            if not ordinary.get("indexed"):
                self.assertEqual(ordinary, info)
            else:
                self.assertEqual(ordinary["candidate"], info["indexed"]["candidate"])

    def test_reader_cleanup(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            original = subprocess.Popen
            record = []

            def reader(command, *args, **kwargs):
                self.assertEqual(command[:3], ["lean", "-M1100", "--run"])
                # Replace only the reader. A missed kill or blocked input
                # cannot be hidden by a normal process exit.
                proc = original([sys.executable, "-I", "-c", code], *args, **kwargs)
                record.append(proc)
                return proc

            header = json.dumps({"engine": "auto", "candidate": {"parsed": {}}})
            for failure in ("timeout", "decode", "abort"):
                code = ("import sys, time\n" +
                        ("sys.stdout.buffer.write(b'\\xff\\n'); sys.stdout.flush()" if failure == "decode" else
                         f"print({header!r}, flush=True)") + "\ntime.sleep(10)")
                with patch.object(probe, "ROOT", folder), patch("verify_fixed.run"), \
                     patch.object(lake_build, "lean_environment", return_value=os.environ), \
                     patch.object(subprocess, "Popen", reader), patch.object(probe, "PROBE_TIMEOUT", .08):
                    if failure == "timeout":
                        info = probe.discover(SOURCE, False, lambda _: None)
                        with patch.object(probe, "search", side_effect=AssertionError):
                            self.assertIsNone(probe.diagnose(SOURCE.read_bytes(), {}, probe=info["probe"]))
                    elif failure == "decode":
                        with self.assertRaises(UnicodeDecodeError):
                            probe.discover(SOURCE, False, lambda _: None)
                    else:
                        with self.assertRaises(BrokenPipeError):
                            probe.discover(SOURCE, False, Mock(side_effect=BrokenPipeError))
                self.assertLess(record[-1].returncode, 0)
                with self.assertRaises(ChildProcessError):
                    os.waitpid(record[-1].pid, os.WNOHANG)
                with (folder / ".lake/hence-build.lock").open("a") as lock:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)


if __name__ == "__main__":
    unittest.main()
