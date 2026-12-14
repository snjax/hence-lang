"""Check fail-closed handling of Lean subprocess results without starting Lean."""
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

import verify

MODULES = ("Expected", "Certificate", "Request")


class Replay(TestCase):
    def exercise(self, fault=None, target=None):
        checked = []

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
            obj.write_bytes(b"image")
            output = {"Expected": "ABI []\n", "Certificate": ""}.get(obj.stem)
            if obj.stem == "Request":
                if fault == "rewrite":
                    (obj.parent / target).write_bytes(b"other")
                axiom = "sorryAx" if fault == "axiom" else "propext"
                output = f"'FormalEVM.Request.delivered' depends on axioms: [{axiom}]\n"
            return CompletedProcess(cmd, 0, output, "")

        with TemporaryDirectory() as tmp, patch.object(verify.subprocess, "run", run):
            result = verify.replay({"Certificate.lean": "", "abi.json": "[]"}, Path(tmp), "", "")
        self.assertCountEqual(checked, MODULES)
        self.assertEqual(result, "[]\n")

    def test_complete(self):
        self.exercise()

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

    def test_strict(self):
        with self.assertRaisesRegex(SystemExit, "Unexpected axioms"):
            self.exercise("axiom")


if __name__ == "__main__":
    main()
