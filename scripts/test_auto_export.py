"""Compare CLI discovery with the independent scalar parser, including Lake prerequisites."""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import auto
import hence
import verify_auto
import verify_fixed

ROOT = verify_auto.ROOT


def imports(path):
    return set(re.findall(r"^import (Hence[.\w]+)", path.read_text(), re.MULTILINE))


@contextmanager
def built_by(driver):
    """Record only this driver's build requests, even in a warm checkout.

    Execute the actual Lake commands. An olean left over from another test
    must not hide a missing build dependency of an entry point or certificate.
    """
    built = set()
    run = driver.run

    def observed(root, *args):
        if args[0] == "build":
            todo = list(args[1:])
            while todo:
                name = todo.pop()
                if name not in built:
                    built.add(name)
                    todo.extend(imports(root.joinpath(*name.split(".")).with_suffix(".lean")))
        if "--run" in args:
            entry = args[args.index("--run") + 1]
            missing = imports(root / entry) - built
            if missing:
                raise AssertionError(f"{entry} needs Lake targets {sorted(missing)}")
        return run(root, *args)

    with patch.object(driver, "run", observed):
        yield built


class Export(unittest.TestCase):
    def check_export(self, name, engine, parameters):
        path = ROOT / f"examples/auto/{name}.hence"
        raw = path.read_bytes()
        with built_by(verify_fixed) as discovery:
            info = hence.discover(path, candidate=True, engine=engine)
        self.assertEqual(info["engine"], "auto")
        parsed = auto.frontend(raw, info["candidate"])
        self.assertEqual("constructor" in parsed, bool(parameters))
        if parameters:
            self.assertEqual([p["type"] for p in parsed["abi"][0]["inputs"]], parameters)
        else:
            self.assertTrue(parsed["eventTags"] and parsed["errorTags"])
        self.assertEqual(len(parsed["selectors"]), len(info["methods"]))
        with self.assertRaisesRegex(ValueError, "source changed"):
            auto.frontend(raw + b"\n", info["candidate"])
        with built_by(verify_auto) as verifier:
            independent = verify_auto.parse(raw)
        self.assertEqual(independent, parsed)
        with TemporaryDirectory(dir=verify_auto.WORK) as tmp:
            package = Path(tmp)
            auto.prepare(package, raw, parsed)
            receipt = verify_auto.evidence(package, raw, parsed, create=True)
            (package / "manifest.json").write_bytes(receipt[-1])
            self.assertEqual(verify_auto.evidence(package, raw, independent), receipt)
            self.assertFalse(imports(package / "AutoProof.lean") - (discovery & verifier))
            # A self-consistent manifest cannot replace the approved ABI.
            changed = verify_auto.obj([])
            (package / "abi.json").write_bytes(changed)
            manifest = json.loads(receipt[-1])
            manifest["abi.json"] = hashlib.sha256(changed).hexdigest()
            (package / "manifest.json").write_bytes(verify_auto.obj(manifest))
            with self.assertRaisesRegex(ValueError, "ABI differs from source"):
                verify_auto.verify(path, package)

    def test_implicit(self):
        self.check_export("Authority", None, [])

    def test_explicit(self):
        self.check_export("Treasury", "auto", ["address", "uint256", "address"])

    def test_specialized(self):
        # This is ordinary DSL syntax but has a more specific engine.
        with built_by(verify_fixed):
            info = hence.discover(ROOT / "examples/ledgers/Credits.hence", candidate=True)
        self.assertEqual(info["engine"], "ledger")
        self.assertNotIn("candidate", info)


if __name__ == "__main__":
    unittest.main()
