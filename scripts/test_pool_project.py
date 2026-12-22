"""Source, proof and artifact regressions for the single-file pool interface."""
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import lake_build
import pool_project as project
from pool_project import lp


EXAMPLES = lp.ROOT / "examples/pools/projects"
PRICES = {"V1": (237510, 852), "Liquidity": (380119, 1512), "Stable": (457779, 1871)}


class Projects(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plans = {key: project.resolve((EXAMPLES / (key + ".hence")).read_bytes())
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
                source = (EXAMPLES / ("Full" + name + ".hence")).read_bytes()
                plan = project.resolve(source)
                self.assertTrue(plan.full)
                self.assertEqual(plan.addresses, self.plans[name].addresses)
                images = project.compile_images(plan)
                self.assertEqual(images, self.images[name])
                folder = Path(directory)
                project.write(folder, plan, images)
                top = (folder / (plan.module + ".lean")).read_text()
                self.assertEqual((folder / "project.hence").read_bytes(), source)
                self.assertIn(f"projectSource : List Nat := {lp.literal(source)}", top)
                self.assertIn("PoolPlan.accepts (DSL.PoolSource.deployment projectSource)", top)
                self.assertIn(f"DSL.PoolSource.Translation projectSource {lp.literal(plan.addresses)} "
                              f"DSL.Examples.{name}", top)
                self.assertNotIn("guard transient", top)
                # Reformatting is permitted for new packages. A submitted
                # package still has to bind the exact original bytes.
                with self.assertRaisesRegex(ValueError, "exact project source"):
                    project.prove(replace(plan, source=source + b"\n"), folder, check=True)

    def test_stable_constraints(self):
        source = (EXAMPLES / "FullStable.hence").read_bytes()
        edits = [(b"5999*d", b"5998*d"), (b"d^4", b"d^3"), (b">= shares", b">= shares+1"),
                 (b"dy = max ?", b"dy = min ?"), (b"fee * 2500", b"fee * 0"),
                 (b"+ fee <= dy", b"+ admin <= dy"), (b"unitOut * 2", b"unitOut * 1"),
                 (b"fee * 2500", b"fee * 65536"), (b"unitOut * 2", b"unitOut * 256"),
                 (b"swapAB(amount, minimum)", b"swapAB(minimum, amount)")]
        bad = [source.replace(old, new) for old, new in edits]
        first, *rest = project.check_contracts(self.plans["Stable"], [source] + bad)
        self.assertEqual(first, "ok")
        for edit, result in zip(edits, rest, strict=True):
            with self.subTest(edit=edit):
                self.assertTrue(result.startswith("error "), result)

    def test_stable_economics(self):
        original = (EXAMPLES / "FullStable.hence").read_bytes()
        fee = original.replace(b"fee * 2500", b"fee * 2000")
        admin = original.replace(b"unitOut * 2", b"unitOut * 3")
        curve = original.replace(b"5999*d", b"2999*d").replace(b"6000*", b"3000*")
        edited = curve.replace(b"unitOut * 2", b"unitOut * 3").replace(b"2500", b"2000")
        renamed = edited.replace(b"Coin", b"Asset").replace(b"scale", b"unitScale")
        wrong = edited.replace(b"output.transfer(msg.sender", b"output.transfer(pool")
        self.assertNotEqual(wrong, edited)
        *lines, bad = project.check_contracts(self.plans["Stable"], [fee, admin, curve, edited, renamed, wrong])
        self.assertEqual(lines, ["ok stable 2000 2 6000", "ok stable 2500 3 6000",
                                 "ok stable 2500 2 3000", "ok stable 2000 3 3000", "ok stable 2000 3 3000"])
        self.assertTrue(bad.startswith("error "))
        plan = project.resolve(renamed)
        self.assertEqual(plan.pricing, dict(feeDivisor=2000, adminDivisor=3, curveRate=3000, curveSlope=2999))
        images = project.compile_images(plan)
        self.assertEqual({k for k, v in images.items() if v != self.images["Stable"][k]},
                         {"stable.creation", "stable.runtime"})
        self.assertEqual(plan.price(images)[1:], PRICES["Stable"])
        with TemporaryDirectory(dir=lp.WORK) as directory:
            folder = Path(directory)
            project.write(folder, plan, images)
            top = (folder / "StableLink.lean").read_text()
            for key, value in plan.pricing.items():
                self.assertIn(f"({key} := {value})", top)
            self.assertIn("Floor g 2000 f", top)
            self.assertIn("Floor f 3 (f / 3)", top)
            self.assertIn("Priced.extrema", top)
            with patch.object(project, "audit", side_effect=RuntimeError("ready for kernel")), \
                    patch.object(project, "compile_images", side_effect=AssertionError("assembled in check")):
                with self.assertRaisesRegex(RuntimeError, "ready for kernel"):
                    project.prove(plan, folder, check=True)
                with self.assertRaisesRegex(ValueError, "exact project source"):
                    project.prove(replace(plan, source=original), folder, check=True)
                for key in ("stable.creation", "stable.runtime"):
                    (folder / (key + ".hex")).write_text("0x" + self.images["Stable"][key].hex() + "\n")
                with self.assertRaisesRegex(ValueError, "package mismatch"):
                    project.prove(plan, folder, check=True)

    def test_stable_views(self):
        src = (EXAMPLES / "FullStable.hence").read_bytes().replace(b"fee * 2500", b"fee * 2000")
        src = src.replace(b"external seed", b"external view providerAddress() = provider\n  external seed")
        src = src.replace(b"transition gross", b"external view outstanding() = shares\n  transition gross")
        plan = project.resolve(src)
        self.assertEqual([(g.index, g.field, g.output, g.selector) for g in plan.link.getters],
                         [(3, "provider", "address", 1886278231), (5, "shares", "uint256", 3842847715)])
        self.assertEqual(plan.pricing["feeDivisor"], 2000)
        invalid = [src.replace(b"providerAddress() = provider", b"providerAddress() = msg.sender"),
                   src.replace(b"outstanding() = shares", b"outstanding() = shares + 1"),
                   src.replace(b"outstanding()", b"outstanding(n: UInt)"),
                   src.replace(b"outstanding()", b"totalShares()"),
                   src.replace(b"output.transfer(msg.sender", b"output.transfer(pool")]
        for case, result in zip(invalid, project.check_contracts(plan, invalid), strict=True):
            self.assertNotEqual(src, case)
            self.assertTrue(result.startswith("error "), result)
        images = project.compile_images(plan)
        with TemporaryDirectory(dir=lp.WORK) as tmp:
            folder = Path(tmp)
            project.write(folder, plan, images)
            top = (folder / "StableLink.lean").read_text()
            self.assertIn("Stable.withViews", top)
            self.assertIn("Floor g 2000 f", top)
            with patch.object(project, "audit", side_effect=RuntimeError("ready for kernel")), \
                    patch("stable.runtime", side_effect=AssertionError("assembled in check")), \
                    patch("stable.artifacts", side_effect=AssertionError("assembled in check")):
                with self.assertRaisesRegex(RuntimeError, "ready for kernel"):
                    project.prove(plan, folder, check=True)

    def test_fee_source(self):
        for name in ("V1", "Liquidity"):
            with self.subTest(profile=name):
                self.check_fee_source(name)

    def check_fee_source(self, name):
        source = (EXAMPLES / f"Fee{name}.hence").read_bytes()
        plan = project.resolve(source)
        self.assertEqual(plan.addresses, self.plans[name].addresses)
        self.assertEqual(plan.net_permille, 995)
        images = project.compile_images(plan)
        preview = plan.preview(images)
        self.assertEqual((preview["netPermille"], preview["feePermille"]), (995, 5))
        self.assertEqual((preview["pool_deploy_gas_empty_access_list"], preview["pool_runtime_bytes"]),
                         PRICES[name])
        with TemporaryDirectory(dir=lp.WORK) as directory:
            folder = Path(directory)
            project.write(folder, plan, images)
            top = (folder / "PoolLink.lean").read_text()
            self.assertIn(f"projectSource : List Nat := {lp.literal(source)}", top)
            self.assertIn(f"PricedTranslation projectSource {lp.literal(plan.addresses)} DSL.Examples.{name} 995", top)
            self.assertIn("(by decide +kernel) (netPermille := 995) ∧", top)
            self.assertIn("(1000 * x + 995 * dx) * dy ≤ 995 * dx * y", top)
            self.assertIn("1000 * (x * dy) < 995 * (dx * (y - dy))", top)
            if name == "Liquidity":
                self.assertIn("row.fees = 5 * (dx * (y - dy)) * supply^2", top)
                self.assertIn("row.rounding = (995 * (dx * (y - dy)) - 1000 * (x * dy)) * supply^2", top)
            self.assertNotIn("const netPermille", top)
            # Reconstruct only the pre-audit comparison here. The independent
            # kernel test in test_pool_source.py checks both declarations.
            with patch.object(project, "audit", side_effect=RuntimeError("ready for kernel")), \
                    patch.object(project, "compile_images", side_effect=AssertionError("assembled in check")):
                with self.assertRaisesRegex(RuntimeError, "ready for kernel"):
                    project.prove(plan, folder, check=True)
                with self.assertRaisesRegex(ValueError, "exact project source"):
                    project.prove(replace(plan, source=source.replace(b"995", b"997")), folder, check=True)
                files = ["PoolLink.lean", "PoolLink/DSL/Examples/V1.lean",
                         "PoolLink/DSL/Examples/V1Math.lean", f"PoolLink/{name}/QuotePaths.lean"]
                if name == "Liquidity":
                    files.append("PoolLink/DSL/Examples/Liquidity.lean")
                for filename in files:
                    path = folder / filename
                    text = path.read_bytes()
                    self.assertIn(b"995", text)
                    path.write_bytes(text.replace(b"995", b"997", 1))
                    with self.subTest(file=filename), self.assertRaisesRegex(ValueError, "package mismatch"):
                        project.prove(plan, folder, check=True)
                    path.write_bytes(text)
                for key in plan.names[:2]:
                    (folder / (key + ".hex")).write_text("0x" + self.images[name][key].hex() + "\n")
                with self.assertRaisesRegex(ValueError, "package mismatch"):
                    project.prove(plan, folder, check=True)

    def test_literal_fee(self):
        for name, n in (("V1", 991), ("Liquidity", 943)):
            with self.subTest(profile=name), TemporaryDirectory(dir=lp.WORK) as tmp:
                src = (EXAMPLES / f"Full{name}.hence").read_bytes().replace(b"997", str(n).encode())
                plan = project.resolve(src)
                self.assertEqual(plan.net_permille, n)
                self.assertEqual(plan.pricing, dict(netPermille=n, feePermille=1000-n))
                images = project.compile_images(plan)
                self.assertEqual(images, project.compile_images(replace(self.plans[name], net_permille=n)))
                self.assertNotEqual(images, self.images[name])
                folder = Path(tmp)
                project.write(folder, plan, images)
                top = (folder / "PoolLink.lean").read_text()
                self.assertIn(f"projectSource : List Nat := {lp.literal(src)}", top)
                self.assertIn(f"PoolSource.Translation projectSource {lp.literal(plan.addresses)} "
                              f"DSL.Examples.{name} ∧", top)
                self.assertIn(f"(by decide +kernel) (netPermille := {n}) ∧", top)
                self.assertIn(f"(1000 * x + {n} * dx) * dy ≤ {n} * dx * y", top)
                self.assertIn(f"1000 * (x * dy) < {n} * (dx * (y - dy))", top)
                if name == "Liquidity":
                    self.assertIn(f"row.fees = {1000-n} * (dx * (y - dy)) * supply^2", top)
                    self.assertIn(f"row.rounding = ({n} * (dx * (y - dy)) - 1000 * (x * dy)) * supply^2", top)
                with patch.object(project, "audit", side_effect=RuntimeError("ready for kernel")), \
                        patch.object(project, "compile_images", side_effect=AssertionError("assembled in check")):
                    with self.assertRaisesRegex(RuntimeError, "ready for kernel"):
                        project.prove(plan, folder, check=True)
                    with self.assertRaisesRegex(ValueError, "package mismatch"):
                        project.prove(replace(plan, inferred_rate=False), folder, check=True)
                    with self.assertRaisesRegex(ValueError, "package mismatch"):
                        project.prove(replace(plan, net_permille=997), folder, check=True)

    def test_fee_grammar(self):
        for name in ("V1", "Liquidity"):
            with self.subTest(profile=name):
                self.check_fee_grammar(name)

    def check_fee_grammar(self, name):
        source = (EXAMPLES / f"Fee{name}.hence").read_bytes()
        fixed = (EXAMPLES / f"Full{name}.hence").read_bytes()
        valid = [343, 995, 997, 999]
        cases = [(source.replace(b"995", str(n).encode()), f"ok {n}") for n in valid]
        cases.append((source.replace(b"netPermille", b"swapFactor"), "ok 995"))
        cases.extend((fixed.replace(b"997", str(n).encode()), "ok" if n == 997 else f"ok inferred {n}")
                     for n in valid)
        bad = [
            *(source.replace(b"995", n) for n in (b"0", b"342", b"1000", b"1001", b"-3", b"995 + 1")),
            source.replace(b"const netPermille = 995", b""),
            source.replace(b"995", b"995 const netPermille = 997"),
            source.replace(b"netPermille * dx", b"997 * dx"),
            source.replace(b"netPermille * (y - dy)", b"997 * (y - dy)"),
            source.replace(b"netPermille *", b"997 *"),
            *(source.replace(b"netPermille", key) for key in
              (b"pool", b"assetA", b"Provider", b"reserveA", b"require", b"dx")),
            *(fixed.replace(b"997", n) for n in (b"342", b"1000")),
            fixed.replace(b"997 * dx", b"995 * dx"),
            fixed.replace(b"997 * (y - dy)", b"995 * (y - dy)"),
            fixed.replace(b"997", b"995").replace(b"1000 * x", b"1001 * x"),
            fixed.replace(b"997", b"995").replace(b"output.transfer(msg.sender", b"output.transfer(pool"),
        ]
        lines = project.check_contracts(self.plans[name], [s for s, _ in cases] + bad)
        self.assertEqual(lines[:len(cases)], [line for _, line in cases])
        for i, line in enumerate(lines[len(cases):]):
            with self.subTest(index=i):
                self.assertTrue(line.startswith("error "), line)

    def test_fee_operand_relocation(self):
        # ADDRESS, PUSH2 operands and jump destinations can have the same
        # numeric value. Check the entire image, including both token images.
        from link import compile_images
        self.assertLess(342 * 2**161, 1000 * 10**48)
        self.assertGreater(343 * 2**161, 1000 * 10**48)
        samples = {343, 405, 481, 512, 514, 547, 558, 598, 746, 767, 768, 940, 995, 997, 999}
        links = (link for name in ("V1", "Liquidity") for link in
                 (self.plans[name].link, lp.Link(514, 997, 995, name), lp.Link(256, 30, 40, name)))
        for link in links:
            creation, runtime = link.images[:2]
            fixed = compile_images(link)
            cost = lp.gas(fixed[creation], fixed[runtime])[2]
            source = (f"link {link.profile} nonzero outsideCancunPrecompiles {{pool := {link.pool}, "
                      f"assetA := {link.a}, assetB := {link.b}}}")
            for n in range(343, 1000):
                with self.subTest(link=link, rate=n):
                    expected = dict(fixed)
                    code = bytearray(fixed[runtime])
                    for pc in map(link.pc, (516, 576)):
                        self.assertEqual(code[pc-1:pc+3], bytes.fromhex("6103e502"))
                        code[pc:pc+2] = n.to_bytes(2, "big")
                    expected[runtime] = bytes(code)
                    expected[creation] = fixed[creation][:-len(code)] + code
                    candidate = compile_images(link, net_permille=n)
                    self.assertEqual(candidate, expected)
                    price = lp.gas(candidate[creation], candidate[runtime])[2]
                    self.assertEqual(price, cost - (24 if n % 256 == 0 else 0))
                    if n in samples:
                        with TemporaryDirectory(dir=lp.WORK) as directory:
                            folder = Path(directory)
                            lp.proof(folder, source, candidate, net_permille=n)
                            proof = (folder / f"PoolLink/{link.profile}/QuotePaths.lean").read_text()
                            self.assertIn(f"⟨{link.pc(518)},[{n},n,", proof)
                            self.assertIn(f"⟨{link.pc(578)},[{n},((y", proof)
                            self.assertIn(f"(netPermille := {n}) ∧", (folder / "PoolLink.lean").read_text())
                            if link.profile == "Liquidity":
                                # 997 is also a PC in the LP update. No fee substitution there.
                                changes = (folder / "PoolLink/Liquidity/ChangePaths.lean").read_text()
                                self.assertIn(f"⟨{link.pc(997)},[128,", changes)
            for n in (0, 342, 1000):
                with self.assertRaises(ValueError):
                    compile_images(link, net_permille=n)

    def test_changed_contract(self):
        plan = self.plans["Explicit"]
        text = (EXAMPLES / "FullV1.hence").read_bytes().partition(b"contract V1")[2]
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
        commands += [f"example : Hence.PoolPlan.accepts src {args} = {yes} := by decide +kernel"
                     for args, yes in checks]
        with TemporaryDirectory(dir=lp.WORK) as tmp:
            test = Path(tmp) / "CheckPlan.lean"
            test.write_text(parser + "\n".join(commands) + "\n")
            lp.run(lp.ROOT, "env", "lean", "--trust=0", str(test))

    def test_region_bytes(self):
        """A relocated fee and the following opcode must both match the proof."""
        import segments
        body = bytes([0x5b]) * 240 + bytes([0x61, 0x09, 0xc4, 0x80])
        proof = segments.segment("copy", 240, len(body), "", code=body, scan_region=True)
        text = "import Hence.IR.Scan\nimport Hence.IR.Region.Steps\nnamespace Hence\nopen EVM\n"
        failures = []
        for name, raw in (("Good", body), ("Fee", body[:-2] + b"\xc5\x80"),
                          ("Opcode", body[:-1] + b"\x50")):
            text += f"namespace {name}\ndef code : Bytes := {list(raw)}\n{proof}end {name}\n"
            if raw != body:
                failures.append(text[:text.rindex("have facts : IR.Region.sees")].count("\n") + 1)
        lp.run(lp.ROOT, "build", "Hence.IR.Scan", "Hence.IR.Region.Steps")
        with TemporaryDirectory() as tmp:
            test = Path(tmp) / "Bindings.lean"
            test.write_text(text + "end Hence\n")
            result = lake_build.run(lp.ROOT, "env", "lean", "--trust=0", str(test),
                                    text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        output = result.stdout + result.stderr
        errors = re.findall(r"Bindings\.lean:(\d+):\d+: error: ([^\n]+)", output)
        self.assertEqual(len(errors), 2, output)
        self.assertCountEqual([int(n) for n, msg in errors if "Tactic `decide`" in msg], failures, output)

    def test_portable_projects(self):
        for name in PRICES:
            with self.subTest(profile=name), TemporaryDirectory(dir=lp.WORK) as tmp:
                plan, images = self.plans[name], self.images[name]
                first = Path(tmp) / "before"
                moved = Path(tmp) / "other location" / "after"
                for folder in (first, moved):
                    folder.mkdir(parents=True)
                    project.write(folder, plan, images)
                self.assertEqual(project.files(first), project.files(moved))
                config = moved / "lakefile.toml"
                canonical = config.read_bytes()
                self.assertTrue(canonical.endswith(project.PORTABLE))
                with project.local_engine(moved):
                    self.assertTrue(config.read_bytes().endswith(project._local_path(moved)))
                self.assertEqual(canonical, config.read_bytes())
                with patch.object(project, "audit", side_effect=RuntimeError("reached audit")):
                    with self.assertRaisesRegex(RuntimeError, "reached audit"):
                        project.prove(plan, moved, check=True)
                    config.write_bytes(canonical.replace(project.PORTABLE, b'path = "/unapproved"\n'))
                    with self.assertRaisesRegex(ValueError, "lakefile.toml"):
                        project.prove(plan, moved, check=True)

    def test_package_binds_lake_dependency(self):
        def fake_audit(folder, *args, **kwargs):
            (folder / "manifest.json").write_text('{"sha256": {}}')

        plan = self.plans["Stable"]
        with TemporaryDirectory(dir=lp.WORK) as tmp, \
                patch.object(project.stable, "audit", side_effect=fake_audit):
            folder = Path(tmp) / "package"
            project.prove(plan, folder, check=False)
            config = folder / "lakefile.toml"
            record = folder / "manifest.json"
            hashes = json.loads(record.read_bytes())["sha256"]
            self.assertEqual(hashes["lakefile.toml"], hashlib.sha256(config.read_bytes()).hexdigest())
            project.prove(plan, folder, check=True)
            project._replace_path(folder, project.PORTABLE, project._local_path(folder))
            with self.assertRaisesRegex(ValueError, "manifest.json"):
                project.prove(plan, folder, check=True)
            # The old writer embedded a relative path and did not record its hash.
            legacy = json.loads(record.read_bytes())
            del legacy["sha256"]["lakefile.toml"]
            record.write_text(json.dumps(legacy, sort_keys=True, indent=2) + "\n")
            project.prove(plan, folder, check=True)

    def test_candidate_is_data(self):
        for name, plan in self.plans.items():
            with TemporaryDirectory(dir=lp.WORK) as directory:
                folder = Path(directory)
                images = self.images[name]
                project.write(folder, plan, images)
                top = plan.module + ".lean"
                generated = (folder / top).read_text()
                self.assertIn(f"#print axioms Hence.{plan.profile}.requested", generated)
                self.assertIn(f"projectSource : List Nat := {lp.literal(plan.source)}", generated)
                self.assertNotIn(plan.source.decode(), generated)
                with patch.object(project, "audit", side_effect=AssertionError("ran altered code")), \
                        patch.object(project, "compile_images", side_effect=AssertionError("assembled in check")):
                    for filename in ("project.hence", "link.hence", "lakefile.toml", top, plan.names[1] + ".hex"):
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
