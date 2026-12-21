"""Exercise the Stable proof cache with a two-module project and the real Lean tools."""
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
import unittest
from unittest.mock import patch

import link_stable as stable
import pool_workspace as ws


MODULES = {"StableLink", "FixedStableB"}
IMAGE = Path("build/lib/lean/FixedStableB.olean")


ABI_FIXTURE = """namespace Hence
def DSL.Examples.Stable.abi := "pool"
def DSL.Examples.Token.abi := "first"
def Request.StableB.abi := "second"
def DSL.abiJson (abi : String) := abi
def _root_.String.compress (s : String) := s
end Hence
"""


class StableCache(unittest.TestCase):
    def setUp(self):
        work = ws.ROOT / ".work"
        work.mkdir(exist_ok=True)
        tmp = TemporaryDirectory(dir=work)
        self.addCleanup(tmp.cleanup)
        self.host = root = Path(tmp.name)
        self.toolchain = (ws.ROOT / "lean-toolchain").read_bytes()
        (root / "lean-toolchain").write_bytes(self.toolchain)
        (root / "lakefile.toml").write_text('name = "hence"\n[[lean_lib]]\nname = "Hence"\n')
        (root / "Hence").mkdir()
        self.dep = root / "Hence/Model.lean"
        self.dep.write_text("def rate : Nat := 2\n")
        (root / "Hence.lean").write_text("import Hence.Model\n")
        subprocess.run(["lake", "--no-cache", "update"], cwd=root, check=True, capture_output=True)
        self.slot = root / ".lake/stable-linked-local-v1"
        self.package = root / "delivery"
        self.poison = self.package / ".lake" / IMAGE
        self.poison.parent.mkdir(parents=True)
        self.poison.write_bytes(b"untrusted")
        (root / ".lake/build").mkdir(parents=True, exist_ok=True)
        (root / ".lake/build/host-only").touch()
        self.enterContext(patch.object(ws, "ROOT", root))
        self.enterContext(patch.dict(os.environ, HENCE_STABLE_CACHE="1"))

    @contextmanager
    def project(self, *, add=1, modules=MODULES):
        with TemporaryDirectory(dir=self.host) as tmp:
            folder = Path(tmp)
            (folder / "lean-toolchain").write_bytes(self.toolchain)
            (folder / "lakefile.toml").write_text(
                'name = "stablelinked"\ndefaultTargets = ["StableLink"]\n'
                '[[lean_lib]]\nname = "FixedStableB"\n[[lean_lib]]\nname = "StableLink"\n'
                '[[require]]\nname = "hence"\npath = ".."\n')
            (folder / "FixedStableB.lean").write_text(
                f"import Hence.Model\ndef fee : Nat := rate + {add}\n")
            (folder / "StableLink.lean").write_text(
                "import FixedStableB\n" + ABI_FIXTURE + "theorem amount : fee = 3 := rfl\n")
            with ws.stable_build(folder, self.package, modules):
                self.assertFalse((folder / ".lake/build/host-only").exists())
                yield folder

    def test_real_replay_and_edits(self):
        for mode in ("cold", "disabled", "warm"):
            enabled = "0" if mode == "disabled" else "1"
            start = monotonic()
            with patch.dict(os.environ, HENCE_STABLE_CACHE=enabled), self.project() as folder:
                self.assertEqual((folder / ".lake" / IMAGE).exists(), mode == "warm")
                with patch.object(stable, "record") as record, patch.object(stable, "roots", return_value=["amount"]):
                    stable.audit(folder, None, None, None, MODULES)
                    source, replay = record.call_args.args[-2:]
                    self.assertIn("'amount'", source)
                    self.assertIn("POOLABI pool\nTOKENABI first\nSIXABI second", source)
                    self.assertEqual({line.split()[-1] for line in replay.splitlines()
                                      if line.startswith("replaying ")}, MODULES)
            print(f"Two modules, cache {mode}, {monotonic() - start:.2f}s", flush=True)
        self.assertEqual(self.poison.read_bytes(), b"untrusted")
        stamp = (self.slot / "stamp").read_bytes()
        # Reuse the unchanged module set. The obsolete proof must be rebuilt
        # and fail, even if the generated dependency's mtime is backdated.
        with self.assertRaisesRegex(SystemExit, "StableLink.lean"):
            with self.project(add=2) as folder:
                self.assertTrue((folder / ".lake/build/hence-sources.json").exists())
                self.assertFalse((folder / ".lake" / IMAGE).exists())
                self.assertFalse((folder / ".lake/build/lib/lean/StableLink.olean").exists())
                os.utime(folder / "FixedStableB.lean", (1, 1))
                stable.run(folder, "--rehash", "--no-cache", "build")
        self.assertEqual((self.slot / "stamp").read_bytes(), stamp)
        stat = self.dep.stat()
        self.dep.write_text("def rate : Nat := 3\n")
        os.utime(self.dep, ns=(stat.st_atime_ns, stat.st_mtime_ns))
        with self.assertRaisesRegex(SystemExit, "StableLink.lean"):
            with self.project() as folder:
                self.assertFalse((folder / ".lake" / IMAGE).exists())
                stable.run(folder, "--rehash", "--no-cache", "build")
        self.assertEqual((self.slot / "stamp").read_bytes(), stamp)

    def test_isolation_and_publication(self):
        def publish():
            with self.project() as folder:
                image = folder / ".lake" / IMAGE
                image.parent.mkdir(parents=True, exist_ok=True)
                image.write_bytes(b"local")

        publish()
        self.assertEqual({p.name for p in self.slot.iterdir()}, {"stamp", "build"})
        with self.assertRaisesRegex(RuntimeError, "replay rejected"):
            with self.project() as folder:
                image = folder / ".lake" / IMAGE
                self.assertEqual(image.read_bytes(), b"local")
                image.write_bytes(b"failed")
                raise RuntimeError("replay rejected")
        with patch.dict(os.environ, HENCE_STABLE_CACHE="0"):
            with self.project() as folder:
                self.assertFalse((folder / ".lake/build").exists())
                (folder / ".lake/build").mkdir(parents=True)
        with self.project(modules={"StableLink"}) as folder:
            self.assertFalse((folder / ".lake/build").exists())
        with patch.object(ws.subprocess, "check_output", return_value=b"different Lean"):
            with self.project() as folder:
                self.assertFalse((folder / ".lake/build").exists())
        self.assertEqual((self.slot / IMAGE).read_bytes(), b"local")
        (self.slot / IMAGE).write_bytes(b"corrupt")
        with self.project() as folder:
            self.assertFalse((folder / ".lake/build").exists())
        publish()
        self.assertEqual((self.slot / IMAGE).read_bytes(), b"local")
        with self.project() as folder:
            # Simulate a much larger project without allocating real space.
            with (folder / ".lake/build/extra").open("wb") as f:
                f.truncate(257 * 1024**2)
        self.assertFalse((self.slot / "build/extra").exists())
        (self.slot / IMAGE).unlink()
        (self.slot / IMAGE).symlink_to(self.poison)
        with self.project() as folder:
            self.assertFalse((folder / ".lake/build").exists())
        publish()
        self.assertFalse((self.slot / IMAGE).is_symlink())
        self.assertEqual(self.poison.read_bytes(), b"untrusted")
        self.assertEqual(list(self.slot.parent.glob("stable-linked-*")), [self.slot])
        for package in (self.host, self.slot, self.slot / "build"):
            with self.assertRaisesRegex(ValueError, "separate"):
                ws.separate_package(package)


if __name__ == "__main__":
    unittest.main()
