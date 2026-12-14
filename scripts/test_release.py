"""Fast tests of the release verifier's comparisons, without invoking the Lean build."""
import json
from pathlib import Path
import tempfile
import unittest

import release
import verify_release as verifier


class Bundle(unittest.TestCase):
    revision = "a" * 40

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.files = {
            "FormalEVM.lean": "import FormalEVM.Token\n",
            "FormalEVM/Token.lean": "namespace Token\nend Token\n",
            "scripts/check.py": "print('check')\n",
            "artifacts/Token.abi.json": '[{"name":"transfer"}]\n',
            "artifacts/token.runtime.hex": "0x6001\n",
            "artifacts/token.creation.hex": "0x6002\n",
            "artifacts/Weighted/Certificate.lean": "import FormalEVM\n",
            "artifacts/manifest.json": json.dumps({"commit": self.revision}),
        }
        for name, data in self.files.items():
            self.write(name, data)
        self.expected = release.inventory(self.root)
        self.original = {k: v for k, v in self.expected.items() if not k.startswith("artifacts/")}
        self.rehash()

    def write(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)

    def rehash(self):
        paths = sorted(p for p in self.root.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        # Recompute the full table exactly as the packager does.
        self.write("SHA256SUMS", "".join(
            f"{release.sha(p.read_bytes())}  {p.relative_to(self.root).as_posix()}\n" for p in paths))

    def check(self):
        files = verifier.snapshot(self.root)
        verifier.check_source(self.root, self.revision, files, self.original)
        verifier.compare("Rebuilt release", files, self.expected)

    def test_match(self):
        self.check()

    def test_unlisted(self):
        self.write("unlisted", "x")
        with self.assertRaisesRegex(ValueError, "SHA256SUMS"):
            self.check()

    def test_commit_is_selected_outside_the_bundle(self):
        self.write("artifacts/manifest.json", json.dumps({"commit": "b" * 40}))
        self.rehash()
        with self.assertRaisesRegex(ValueError, "commit"):
            self.check()

    def test_source_and_script_substitution(self):
        for name in ("FormalEVM.lean", "scripts/check.py"):
            with self.subTest(name=name):
                self.write(name, "")
                self.rehash()
                with self.assertRaisesRegex(ValueError, "Git source: changed"):
                    self.check()
                self.write(name, self.files[name])

    def test_rehashed_artifacts(self):
        variants = {
            "Token.abi.json": '[{"name":"approve"}]\n',
            "token.creation.hex": "0x6003\n",
            "token.runtime.hex": "0x6003\n",
            "Weighted/Certificate.lean": "import Lean\n",
            "manifest.json": json.dumps({"commit": self.revision, "checks": []}),
        }
        for name, value in variants.items():
            with self.subTest(name=name):
                path = "artifacts/" + name
                self.write(path, value)
                self.rehash()
                with self.assertRaisesRegex(ValueError, f"Rebuilt release: changed {path}"):
                    self.check()
                self.write(path, self.files[path])

    def test_missing(self):
        (self.root / "artifacts/token.creation.hex").unlink()
        self.rehash()
        with self.assertRaisesRegex(ValueError, "missing artifacts/token.creation.hex"):
            self.check()

    def test_cache(self):
        self.write(".lake/build/FormalEVM.olean", "")
        self.rehash()
        with self.assertRaisesRegex(ValueError, "unexpected .lake"):
            self.check()

    def test_link(self):
        (self.root / "artifacts/link").symlink_to("../FormalEVM.lean")
        with self.assertRaisesRegex(ValueError, "Link or special"):
            self.check()


if __name__ == "__main__":
    unittest.main()
