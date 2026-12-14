"""Source, proof and artifact regressions for the single-file pool interface."""
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import pool_project as project
from pool_project import lp


EXAMPLES = lp.ROOT / "examples/pools/projects"
PRICES = {"V1": (237510, 852), "Liquidity": (380119, 1512), "Stable": (457779, 1871)}


class Projects(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plans = {key: project.resolve((EXAMPLES / (key + ".fem")).read_bytes())
                     for key in (*PRICES, "Explicit")}
        cls.images = {key: project.compile_images(plan) for key, plan in cls.plans.items()}

    def test_economics_and_exports(self):
        for name, (gas, size) in PRICES.items():
            plan, images = self.plans[name], self.images[name]
            preview = plan.preview(images)
            self.assertEqual(preview["profile"], name)
            self.assertEqual(preview["pool_runtime_bytes"], size)
            self.assertEqual(preview["pool_deploy_gas_empty_access_list"], gas)
            self.assertEqual(preview["create"]["order"][-1], "pool")
            self.assertEqual(preview["addresses"]["pool"],
                             "0xcf7ed3acca5a467e9e704c703e8d87f634fb0fc9" if name == "Stable"
                             else "0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0")
            for field, bad in (("gas", gas - 1), ("size", size - 1)):
                limited = replace(plan, request=replace(plan.request, **{field: bad}))
                with self.assertRaisesRegex(ValueError, "maxPool"):
                    project.theorem(limited, images)

    def test_full_sources(self):
        for name in PRICES:
            with self.subTest(profile=name), TemporaryDirectory(dir=lp.WORK) as directory:
                source = (EXAMPLES / ("Full" + name + ".fem")).read_bytes()
                plan = project.resolve(source)
                self.assertTrue(plan.full)
                self.assertEqual(plan.addresses, self.plans[name].addresses)
                images = project.compile_images(plan)
                self.assertEqual(images, self.images[name])
                folder = Path(directory)
                project.write(folder, plan, images)
                top = (folder / (plan.module + ".lean")).read_text()
                self.assertEqual((folder / "project.fem").read_bytes(), source)
                self.assertIn(f"projectSource : List Nat := {lp.literal(source)}", top)
                self.assertIn("PoolPlan.accepts (DSL.PoolSource.deployment projectSource)", top)
                self.assertIn(f"DSL.PoolSource.Translation projectSource {lp.literal(plan.addresses)} "
                              f"DSL.Examples.{name}", top)
                self.assertNotIn("guard transient", top)
                # Reformatting is permitted for new packages. A submitted
                # package still has to bind the exact original bytes.
                with self.assertRaisesRegex(ValueError, "exact project source"):
                    project.prove(replace(plan, source=source + b"\n"), folder, check=True)

    def test_changed_contract(self):
        plan = self.plans["Explicit"]
        text = (EXAMPLES / "FullV1.fem").read_bytes().partition(b"contract V1")[2]
        source = plan.source + b"contract V1" + text
        with self.assertRaisesRegex(ValueError, "swapA, swapB"):
            project.resolve(source.replace(b"997 * dx", b"998 * dx"))
        with TemporaryDirectory(dir=lp.WORK) as directory:
            marker = Path(directory) / "ran"
            payload = f'\n#eval IO.FS.writeFile "{marker}" "ran"'.encode()
            with self.assertRaisesRegex(ValueError, "unexpected character"):
                project.resolve(source + payload)
            self.assertFalse(marker.exists())
        with self.assertRaisesRegex(ValueError, "6144"):
            project.resolve(source + b" " * 6144)

    def test_explicit(self):
        plan, images = self.plans["Explicit"], self.images["Explicit"]
        self.assertEqual(plan.addresses, (256, 30, 40))
        self.assertIsNone(plan.preview(images)["create"])
        self.assertNotIn("createdAt", project.theorem(plan, images))
        for key, value in images.items():
            self.assertEqual(value, lp.read_image(lp.ROOT / "backend" / (key + ".hex")))

    def test_grammar(self):
        invalid = [
            "", "deploy V1 {}", "deploy Stable {coinA=11 coinB=12 pool=13}",
            "deploy V1 {creator=11 assetA=12}", "deploy V1 {creator=11 creator=12}",
            "deploy V1 {pool=11 assetA=12 assetB=12}",
            "deploy V1 {pool=11 assetA=12 assetB=13 creator=12}",
            "deploy V1 {creator=11 fee=3}", "deploy V1 {creator=11 maxPoolBytes=0}",
            "deploy V1 {creator=11 maxPoolGas=0}",
            "deploy V1 {pool=11 assetA=12 assetB=13 nonce=0}",
            "deploy V1 {creator=11} deploy V1 {creator=12}",
            "deploy V1 {creator=11} -- nothing", "deploy V1 {creator=11} #eval IO.println 1",
            "deploy V1 {creator=11}\x00", "deploy V1 {creator=11}\u200b",
            "deploy V1 {creator=(11)}", "deploy V1 {creator=11 nonce=-1}",
            f"deploy Stable {{creator=11 nonce={2**64 - 4}}}",
            f"deploy V1 {{creator=11 nonce={2**64 - 3}}}",
            *(f"deploy V1 {{creator={x}}}" for x in ("0", "10", "0x", "0xabcg", 2**160)),
        ]
        cases = [s.encode() for s in invalid] + [
            f"deploy Stable {{creator=11 nonce={2**64 - 5}}}".encode(),
            b"deploy Stable{coinC=14\tcoinB=0xD coinA=12\r\npool=11}",
        ]
        lines = project.parse_all(cases)
        for source, line in zip(invalid, lines):
            with self.subTest(source=source), self.assertRaises(ValueError):
                project.decode(line)
        self.assertEqual(project.decode(lines[-2]).origin.nonce, 2**64 - 5)
        self.assertEqual(project.decode(lines[-1]).pins, (11, 12, 13, 14))
        with self.assertRaisesRegex(ValueError, "1024"):
            project.resolve(b" " * 1025)

    def test_wrong_pin(self):
        plan = self.plans["Liquidity"]
        with patch.object(lp.Origin, "link", return_value=plan.declaration):
            with self.assertRaisesRegex(ValueError, "disagree"):
                project.resolve(plan.source.replace(b"aa3", b"aa4"))

    def test_kernel_acceptance(self):
        # Bypass Python's checks deliberately. A stale plan or a relaxed bound
        # must still fail when the kernel computes the public predicate.
        parser, _ = (lp.ROOT / "scripts/PoolPlan.lean").read_text().split("-- CLI\n")
        source = b"deploy V1{pool=256 assetA=30 assetB=40 maxPoolGas=219114 maxPoolBytes=767}"
        checks = [
            (".v1 [256,30,40] 0 0 219114 767", "true"),
            (".v1 [256,30,40] 0 0 219115 767", "false"),
            (".v1 [256,30,40] 0 0 219114 768", "false"),
            (".v1 [256,40,30] 0 0 219114 767", "false"),
            (".v1 [256,30,40] 11 0 219114 767", "false"),
            (".liquidity [256,30,40] 0 0 219114 767", "false"),
        ]
        commands = ["set_option maxRecDepth 32000", "set_option maxHeartbeats 12000000",
                    f"def src : List Nat := {lp.literal(source)}"]
        commands += [f"example : FormalEVM.PoolPlan.accepts src {args} = {yes} := by decide +kernel"
                     for args, yes in checks]
        with TemporaryDirectory(dir=lp.WORK) as tmp:
            test = Path(tmp) / "CheckPlan.lean"
            test.write_text(parser + "\n".join(commands) + "\n")
            lp.run(lp.ROOT, "env", "lean", "--trust=0", str(test))

    def test_candidate_is_data(self):
        for name, plan in self.plans.items():
            with TemporaryDirectory(dir=lp.WORK) as directory:
                folder = Path(directory)
                images = self.images[name]
                project.write(folder, plan, images)
                top = plan.module + ".lean"
                generated = (folder / top).read_text()
                self.assertIn(f"#print axioms FormalEVM.{plan.profile}.requested", generated)
                self.assertIn(f"projectSource : List Nat := {lp.literal(plan.source)}", generated)
                self.assertNotIn(plan.source.decode(), generated)
                with patch.object(project, "audit", side_effect=AssertionError("ran altered code")), \
                        patch.object(project, "compile_images", side_effect=AssertionError("assembled in check")):
                    for filename in ("project.fem", "link.fem", "lakefile.toml", top, plan.names[1] + ".hex"):
                        path = folder / filename
                        data = path.read_bytes()
                        path.write_bytes(data + b"\n")
                        with self.subTest(profile=name, file=filename), self.assertRaises(ValueError):
                            project.prove(plan, folder, check=True)
                        path.write_bytes(data)
                    with self.assertRaisesRegex(ValueError, "exact project source"):
                        project.prove(replace(plan, source=plan.source + b"\n"), folder, check=True)


if __name__ == "__main__":
    unittest.main()
