"""Fast tests of the release verifier's comparisons, without invoking the Lean build."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check
import liquidity_trace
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
            "examples/liquidity/traders.json": '{"calls":[{"expect":58}]}\n',
            "artifacts/LiquidityTrace/LiquidityTrace.lean": "import FormalEVM.Liquidity.HistoryWorld\n",
            "artifacts/LiquidityTrace/LiquidityReceipts.lean": "import LiquidityTrace\n",
            "artifacts/LiquidityTrace/receipts.json": '[{"data":"0x3a"}]\n',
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
        for name in ("FormalEVM.lean", "scripts/check.py", "examples/liquidity/traders.json"):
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
            "LiquidityTrace/LiquidityTrace.lean": "import Lean\n",
            "LiquidityTrace/LiquidityReceipts.lean": "import Lean\n",
            "LiquidityTrace/receipts.json": '[{"data":"0x3b"}]\n',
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

    def test_trace_export(self):
        self.write("scripts/LiquidityReceipts.lean.in", "")
        files = {Path(name).name: data for name, data in self.files.items()
                 if name.startswith("artifacts/LiquidityTrace/")}
        for name, data in files.items():
            self.write(".work/LiquidityTrace/" + name, data)
        evidence = [liquidity_trace.evidence(files)]
        for name in [None, *files]:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                if name is None:
                    info = release.export_trace(self.root, Path(tmp), evidence)
                    self.assertEqual(info["theorem"], "FormalEVM.Liquidity.Trace.receipts")
                    self.assertEqual((Path(tmp) / info["receiptProof"]).read_text(), files["LiquidityReceipts.lean"])
                else:
                    key = ".work/LiquidityTrace/" + name
                    self.write(key, files[name] + " ")
                    with self.assertRaisesRegex(ValueError, "changed Liquidity"):
                        release.export_trace(self.root, Path(tmp), evidence)
                    self.write(key, files[name])

    def test_migration_export(self):
        names = ("Spec1", "Spec2", "Witness1", "Witness2", "Required", "Upgrade")
        files = {n + ".lean": f"-- {n}\n" for n in names}
        hashes = {n: release.sha(text.encode()) for n, text in files.items()}
        evidence = ["Replayed SumUpgrade. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/SumUpgrade/" + n, text)
        for n in [None, *files]:
            with self.subTest(name=n), tempfile.TemporaryDirectory() as tmp:
                if n is None:
                    info = release.export_upgrade(self.root, Path(tmp), evidence)
                    self.assertEqual(info["theorem"], "FormalEVM.upgradeChecked")
                    self.assertEqual((Path(tmp) / info["proof"]).read_text(), files["Upgrade.lean"])
                else:
                    key = ".work/SumUpgrade/" + n
                    self.write(key, files[n] + " ")
                    with self.assertRaisesRegex(ValueError, "Unexpected SumUpgrade proof"):
                        release.export_upgrade(self.root, Path(tmp), evidence)
                    self.write(key, files[n])
        self.write(".work/SumUpgrade/Another.lean", "")
        with self.assertRaisesRegex(ValueError, "Incomplete SumUpgrade proof"):
            release.export_upgrade(self.root, self.root / "artifacts", evidence)

    def test_proxy_export(self):
        names = ("Spec1", "Spec2", "Witness1", "Witness2", "Required", "Upgrade", "Placement", "Plan")
        files = {n + ".lean": f"-- {n}\n" for n in names}
        files.update({n: "{}" for n in ("plan.json", "Implementations.abi.json", "Proxy.abi.json")})
        for role in ("First", "Second", "Proxy"):
            for kind in ("creation", "runtime"):
                files[f"{role}.{kind}.hex"] = "00"
        hashes = {n: release.sha(text.encode()) for n, text in files.items()}
        evidence = ["Replayed SumProxy. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/SumProxy/" + n, text)
        with tempfile.TemporaryDirectory() as tmp:
            info = release.export_proxy(self.root, Path(tmp), evidence)
            self.assertEqual(info["theorem"], "FormalEVM.AccountBundle.prepared")
            for n, text in files.items():
                self.assertEqual((Path(tmp) / "SumProxy" / n).read_text(), text)
        for n in files:
            key = ".work/SumProxy/" + n
            self.write(key, files[n] + " ")
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Unexpected SumProxy proof"):
                release.export_proxy(self.root, self.root / "artifacts", evidence)
            self.write(key, files[n])

    def test_flash_allowance_export(self):
        files = {"creation.hex": "6001", "runtime.hex": "01", "scenario.json": "{}", "Certificate.lean": ""}
        hashes = {n: release.sha(text.encode()) for n, text in files.items()}
        evidence = ["Replayed FlashAllowance. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/FlashAllowance/" + n, text)
        with tempfile.TemporaryDirectory() as tmp:
            info = release.export_allowance(self.root, Path(tmp), evidence)
            self.assertEqual(info["theorem"], "FormalEVM.Flash.Allowance.delivered")
            self.assertEqual(info["creation"]["sha256"], release.sha(bytes.fromhex("6001")))
            self.assertEqual(info["runtime"]["bytes"], 1)
        for name in files:
            self.write(".work/FlashAllowance/" + name, files[name] + " ")
            with self.assertRaisesRegex(ValueError, "Unexpected FlashAllowance proof"):
                release.export_allowance(self.root, self.root / "artifacts", evidence)
            self.write(".work/FlashAllowance/" + name, files[name])

    def test_example_templates(self):
        self.write("examples/Price.fem", "")
        self.write("examples/tokens/Token.fem", "")
        for category in ("cells", "deferred"):
            for suffix in ("fem", "lean.in"):
                self.write(f"examples/{category}/{category.title()}.{suffix}", "")
        self.assertEqual({p.stem for p in release.example_sources(self.root)}, {"Price", "Cells", "Deferred"})
        self.write("examples/Deferred.fem", "")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            release.example_sources(self.root)

    def test_replay_copy(self):
        for name in ("build/Token.olean", "replay/Token.olean", "build/Token.olean.private",
                     "replay/Token.olean.server"):
            with (self.subTest(name=name), tempfile.TemporaryDirectory() as tmp,
                  patch.object(check, "ROOT", Path(tmp)), patch.object(check, "LIB", Path(tmp) / "build")):
                check.LIB.mkdir()
                (check.LIB / "Token.olean").write_bytes(b"original")
                marks = check.freeze(Path(tmp) / "replay", [Path(tmp) / "Token.lean"])
                check.unchanged(marks)
                (Path(tmp) / name).write_bytes(b"modified")
                with self.assertRaisesRegex(SystemExit, "Module changed"):
                    check.unchanged(marks)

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
