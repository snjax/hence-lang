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
import hence_alpha as hence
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
    def check_export(self, name, engine, parameters, adapter):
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
            independent = verify_auto.parse(raw, direct=True)
        self.assertEqual(independent, parsed)
        self.assertNotIn("Hence.IR.Auto.Instruction", discovery | verifier)
        with TemporaryDirectory(dir=verify_auto.WORK) as tmp:
            package = Path(tmp)
            auto.prepare(package, raw, parsed)
            receipt = verify_auto.evidence(package, raw, parsed, create=True)
            (package / "manifest.json").write_bytes(receipt[-1])
            self.assertEqual(verify_auto.evidence(package, raw, independent), receipt)
            with built_by(verify_auto) as replay, patch.object(verify_auto.auto_trust, "check") as check:
                init, runtime, proof, _ = receipt
                verify_auto.certify(raw, init, runtime, verify_auto.obj(independent["abi"]), proof,
                                    batch=verify_auto.auto_parameter.batch(independent))
            expected = check.call_args.args[2]
            required = set(re.findall(r"^import (Hence[.\w]+)", expected, re.MULTILINE))
            self.assertFalse((required | imports(package / "AutoProof.lean")) - replay)
            adapters = {m for m in verify_auto.SUPPORT if ".Lifecycle." in m}
            self.assertEqual(adapters & replay, {"Hence.IR.Auto.Lifecycle." + adapter})
            self.assertNotIn("Hence.IR.Auto.Grouped", replay)
            # An incoming import cannot trigger a Lake target, even with a repaired hash.
            main = package / "AutoProof.lean"
            changed = b"import Hence.IR.Auto.Grouped\n" + receipt[2]
            main.write_bytes(changed)
            manifest = json.loads(receipt[-1])
            manifest[main.name] = hashlib.sha256(changed).hexdigest()
            (package / "manifest.json").write_bytes(verify_auto.obj(manifest))
            with patch.object(verify_auto, "dependencies") as deps, patch.object(verify_auto.auto_trust, "check") as check:
                with self.assertRaisesRegex(ValueError, "proof differs"):
                    verify_auto.audit(package, raw, independent)
                deps.assert_not_called()
                check.assert_not_called()
            main.write_bytes(receipt[2])
            # A self-consistent manifest cannot replace the approved ABI.
            changed = verify_auto.obj([])
            (package / "abi.json").write_bytes(changed)
            manifest = json.loads(receipt[-1])
            manifest["abi.json"] = hashlib.sha256(changed).hexdigest()
            (package / "manifest.json").write_bytes(verify_auto.obj(manifest))
            with self.assertRaisesRegex(ValueError, "ABI differs from source"):
                verify_auto.verify(path, package)

    def test_implicit(self):
        self.check_export("Authority", None, [], "Deploy")

    def test_explicit(self):
        self.check_export("Treasury", "auto", ["address", "uint256", "address"], "Batch")

    def test_single_parameter(self):
        self.check_export("Initial", None, ["uint256"], "Parameter")

    def test_generated_prefixes(self):
        base = "import Hence.IR.Auto.Deploy"
        for source in ("", "import --help", "import Hence.Unknown", base + "\nimport Foo.Bar"):
            with self.assertRaisesRegex(ValueError, "generated Auto import"):
                verify_auto.replay_targets(base, source)
        imports = "import Hence.IR.Auto.FrameGas\nimport Hence.IR.Auto.ConstructorGas\nimport Hence.Automation.Solver"
        expected = "import Hence.IR.Auto.Lifecycle.Parameter"
        targets = verify_auto.replay_targets(expected, imports + "\nnamespace X\nimport Foo.Bar")
        self.assertEqual(set(targets), {m.removeprefix("import ") for m in [expected, *imports.splitlines()]})

    def test_specialized(self):
        # This is ordinary DSL syntax but has a more specific engine.
        with built_by(verify_fixed):
            info = hence.discover(ROOT / "examples/ledgers/Credits.hence", candidate=True)
        self.assertEqual(info["engine"], "ledger")
        self.assertNotIn("candidate", info)


if __name__ == "__main__":
    unittest.main()
