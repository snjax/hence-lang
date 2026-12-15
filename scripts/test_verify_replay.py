"""Check fail-closed handling of Lean subprocess results without starting Lean."""
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from threading import Barrier
from unittest import TestCase, main
from unittest.mock import patch

import verify

MODULES = ("Expected", "Certificate", "Request")


class Replay(TestCase):
    def exercise(self, fault=None, target=None, extra=()):
        checked = []
        overlap = Barrier(2, timeout=5)

        def run(cmd, **kwargs):
            if cmd[0] == "leanchecker":
                self.assertEqual(cmd[1], "-v")
                modules = cmd[2:]
                checked.extend(modules)
                output = "".join(f"replaying {m}\n" for m in reversed(modules)
                                 if (fault, target) != ("omit", m))
                if fault == "duplicate" and target in modules:
                    output += f"replaying {target}\n"
                code = int(fault == "error" and target in modules)
                return CompletedProcess(cmd, code, output, "")
            self.assertEqual(cmd[:2], ["lean", "--trust=0"])
            obj = Path(cmd[-2])
            if fault == "overlap" and obj.stem in {"PropertyExpected", "Certificate"}:
                overlap.wait()
            if fault == "elaborate" and obj.stem == target:
                return CompletedProcess(cmd, 1, "", "elaboration failed")
            if fault == "rewrite_first" and obj.stem == "Certificate":
                (obj.parent / "Expected.olean").write_bytes(b"other")
            if fault != "missing" or obj.stem != target:
                obj.write_bytes(b"image")
            output = "ABI []\n" if obj.stem.endswith("Expected") else ""
            if fault == "abi" and obj.stem == target:
                output = 'ABI ["wrong"]\n'
            if obj.stem.endswith("Request"):
                last = (extra[-1] if extra else "") + "Request" == obj.stem
                if fault == "rewrite" and last:
                    (obj.parent / target).write_bytes(b"other")
                reject = fault == "axiom" and (last if target is None else obj.stem == target)
                axiom = "sorryAx" if reject else "propext"
                output = f"'FormalEVM.Request.delivered' depends on axioms: [{axiom}]\n"
            return CompletedProcess(cmd, 0, output, "")

        with TemporaryDirectory() as tmp, patch.object(verify.lake_build, "read", run):
            jobs = ((prefix, "", "", "", None) for prefix in extra)
            result = verify.replay({"Certificate.lean": "", "abi.json": "[]"}, Path(tmp), "", "",
                                   extensions=jobs)
        self.assertCountEqual(checked, [prefix + m for prefix in ("", *extra) for m in MODULES])
        self.assertEqual(result, "[]\n")

    def test_complete(self):
        self.exercise()

    def test_shared_image(self):
        # Each module must be replayed exactly once, including both final requests.
        self.exercise("overlap", extra=("Property", "TokenLink"))
        for image in ("Expected.olean", "PropertyExpected.olean", "PropertyCertificate.olean.private"):
            with self.subTest(image=image), self.assertRaisesRegex(SystemExit, "Replay input changed"):
                self.exercise("rewrite", image, ("Property",))
        with self.assertRaisesRegex(SystemExit, "Replay failed"):
            self.exercise("omit", "PropertyRequest", ("Property",))
        with self.assertRaisesRegex(SystemExit, "Unexpected axioms"):
            self.exercise("axiom", extra=("Property",))

    def test_batch(self):
        # More branches than workers. A successful sibling must never mask a
        # failed proof, checker, axiom audit or ABI check in another branch.
        extra = ("Property", "Post1", "Post2", "TokenLink")
        self.exercise("overlap", extra=extra)
        for fault, target, message in (
                ("elaborate", "PropertyExpected", "elaboration failed"),
                ("elaborate", "Post1Certificate", "elaboration failed"),
                ("omit", "Post2Request", "Replay failed"),
                ("error", "TokenLinkCertificate", "Replay failed"),
                ("axiom", "Post1Request", "Unexpected axioms"),
                ("abi", "Post2Expected", "ABI differs")):
            with self.subTest(fault=fault), self.assertRaisesRegex(SystemExit, message):
                self.exercise(fault, target, extra)
        for prefixes in (("Property", "Property"), ("",)):
            with self.assertRaisesRegex(ValueError, "Duplicate replay module"):
                self.exercise(extra=prefixes)

    def test_checker(self):
        for module in MODULES:
            for fault in ("error", "omit", "duplicate"):
                with self.subTest(module=module, fault=fault), self.assertRaisesRegex(
                        SystemExit, "Replay failed"):
                    self.exercise(fault, module)

    def test_images(self):
        for image in ("Expected.olean", "Certificate.olean", "Certificate.olean.private"):
            with self.subTest(image=image), self.assertRaisesRegex(SystemExit, "Replay input changed"):
                self.exercise("rewrite", image)

    def test_snapshot(self):
        with self.assertRaisesRegex(SystemExit, "Replay input changed"):
            self.exercise("rewrite_first")
        for target in (*MODULES, "PropertyRequest"):
            with self.subTest(module=target), self.assertRaisesRegex(SystemExit, "Replay input changed"):
                self.exercise("missing", target, ("Property",))

    def test_strict(self):
        with self.assertRaisesRegex(SystemExit, "Unexpected axioms"):
            self.exercise("axiom")


if __name__ == "__main__":
    main()
