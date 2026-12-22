"""Offline tests for the CREATE linker. Full proofs run via check_linked.py --linked."""
from dataclasses import replace
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from link_stable import Binding, Origin, assemble, files, locate, process, record, write
from stable_proof import PAIRS, Pricing, permutation, prices, roots
from stable_views import Getter

ORIGIN = Origin(0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266, 0)
LINK = Binding(0xcf7ed3acca5a467e9e704c703e8d87f634fb0fc9, 0x5fbdb2315678afecb367f032d93f642f64180aa3,
               0xe7f1725e7734ce288f8367e1bb143e90bb3f0512, 0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0)


OWNER = Getter(0, "providerAddress", "provider", "address", 0x706e5257)
SHARES = Getter(10, "outstanding", "shares", "uint256", 0xe50d33e3)


class StableTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.images = assemble(LINK)

    def test_plan(self):
        for i in (0, 1, 10, 2**160, LINK.a, LINK.b, LINK.c):
            with self.assertRaises(ValueError):
                Binding(i, *LINK.coins)
        for pair in [(1,0), (2**160,0), (11,-1), (11,2**64-4)]:
            with self.assertRaises(ValueError):
                locate(Origin(*pair))
        with patch("link_stable.run", return_value="11\n12\n13\n14\n") as run:
            self.assertEqual(locate(Origin(27, 2**64-5)), Binding(14,11,12,13))
            self.assertEqual(run.call_args.args[-2:], (str(2**64-5), "4"))
            with self.assertRaises(ValueError):
                locate(Origin(12, 0))

    def test_labels(self):
        import stable
        reference = stable.runtime()[1]["labels"]
        def coin(size, suffix):
            return 0x5b << (8*(size-1)) | suffix
        for i in range(20):
            for j in range(20):
                link = Binding(399, coin(i+1,4), coin(j+1,32), coin((i+3*j)%20+1,128))
                code, meta = stable.runtime(assets=link.coins, pool=link.pool)
                self.assertEqual(len(code), link.pc(1667))
                for label, pc in reference.items():
                    self.assertEqual(meta["labels"][label], link.pc(pc))
                for pair in PAIRS:
                    permutation(link, code, pair, reference["swap" + pair + ".body"])

    def test_price_operands(self):
        from stable_proof import price_paths
        code = self.images["stable.runtime"]
        for fee, admin, rate in [(2, 2, 512), (257, 30, 1080), (0x5b5b, 0x5b, 6000),
                                 (65535, 255, 24856)]:
            link = replace(LINK, pricing=Pricing(fee, admin, rate))
            raw = assemble(link)["stable.runtime"]
            self.assertEqual(len(raw), len(code))
            self.assertEqual(raw[link.pc(1088):link.pc(1091)], b"\x61" + fee.to_bytes(2, "big"))
            self.assertEqual(raw[link.pc(1097):link.pc(1099)], bytes([0x60, admin]))
            self.assertIn(f"/ {fee}", price_paths("PayPaths", link, raw))
        for case in [(1,2,6000), (2,256,6000), (2,2,511), (2,2,24858), (2,2,513)]:
            with self.assertRaises(ValueError):
                Pricing(*case)
        altered = bytearray(code)
        altered[LINK.pc(1088)] = 0x80
        with self.assertRaisesRegex(ValueError, "PayPaths opcode"):
            price_paths("PayPaths", LINK, altered)

    def test_price_regions(self):
        from stable_proof import price_paths
        for link in (LINK, replace(LINK, pricing=Pricing(2000, 3, 3000), getters=(OWNER,))):
            raw = assemble(link)["stable.runtime"]
            count = 0
            for part in ("CalcPaths", "PredicatePaths", "HintPaths", "PayPaths"):
                original = price_paths(part, link, raw, scan=False)
                scanned = price_paths(part, link, raw)
                statements = r"^theorem .*? := by"
                before = re.findall(statements, original, re.M | re.S)
                self.assertEqual(before, re.findall(statements, scanned, re.M | re.S))
                self.assertEqual(len(before), scanned.count("IR.Region.scan_drop"))
                self.assertNotIn("native_decide", scanned)
                count += len(before)
            self.assertEqual(count, 31)

    def test_price_package_versions(self):
        with TemporaryDirectory() as tmp, patch("link_stable.locate", return_value=LINK), \
                patch("link_stable.audit", side_effect=RuntimeError("reached audit")):
            root = Path(tmp)
            fresh, old = root / "fresh", root / "old"
            for path, supplied in ((fresh, None), (old, {})):
                path.mkdir()
                write(path, LINK, self.images, ORIGIN, supplied=supplied)
                with self.assertRaisesRegex(RuntimeError, "reached audit"):
                    process(ORIGIN, path, True)
            left, right = files(fresh), files(old)
            changed = {name for name in left.keys() | right.keys() if left.get(name) != right.get(name)}
            self.assertEqual(changed, {Path("StableLink/Stable") / f"{name}Paths.lean"
                                       for name in ("Calc", "Predicate", "Hint", "Pay")})
            # Neither a mixed version nor a changed fact can select an alternative proof.
            calc = Path("StableLink/Stable/CalcPaths.lean")
            for data in (right[calc], left[calc].replace(b".lit ", b".lit 1", 1)):
                (fresh / calc).write_bytes(data)
                with self.assertRaises(ValueError):
                    process(ORIGIN, fresh, True)

    def test_scalar_views(self):
        import stable
        from stable_views import growth
        ref = stable.runtime()[1]["labels"]
        for getters, extra, mode in (
            ((OWNER,), 20, 21),  # low five bits collide with seed's selector
            ((SHARES,), 22, "low"),
            ((OWNER, replace(SHARES, index=11)), 42, 21),
        ):
            link = replace(LINK, getters=getters, pricing=Pricing(2000, 3, 3000))
            raw, meta = stable.runtime(assets=link.coins, pool=link.pool, getters=getters, **vars(link.pricing))
            self.assertEqual(raw, assemble(link)["stable.runtime"])
            self.assertEqual(growth(getters), extra)
            self.assertEqual(len(raw), link.pc(1667))
            self.assertEqual(meta["mode"], mode)
            for label, pc in ref.items():
                self.assertEqual(meta["labels"][label], link.pc(pc))
            for i, row in enumerate(getters):
                name = f"getter{i}"
                self.assertEqual(list(meta["methods"])[row.index], name)
                method = meta["methods"][name]
                self.assertEqual(method["signature"], row.name + "()")
                self.assertEqual(2 * raw[13 + method["slot"]], meta["labels"][name])

    def test_scalar_view_replay(self):
        import stable
        from stable_views import specialize
        link = replace(LINK, getters=(OWNER, replace(SHARES, index=11)))
        images = assemble(link)
        raw = images["stable.runtime"]
        first = link.pc(308) - 42
        with patch.object(stable, "runtime", side_effect=AssertionError("unexpected assembly")), \
                patch.object(stable, "artifacts", side_effect=AssertionError("unexpected assembly")), \
                TemporaryDirectory() as tmp:
            write(Path(tmp), link, images, ORIGIN)
            def generated(name):
                return (Path(tmp) / "StableLink" / "Stable" / (name + ".lean")).read_text()
            self.assertIn(".getter0 => ⟨0,0x706e5257,4,", generated("Methods"))
            self.assertIn(".getter1 => ⟨11,0xe50d33e3,4,", generated("Methods"))
            self.assertNotIn("SizedRouter", generated("Methods"))
            self.assertIn("s % 21", generated("Table"))
            self.assertIn("getter1Value", generated("ViewPaths"))
            self.assertIn('s (.scalar "provider")', generated("View"))
            self.assertIn("read .getter1 dec", generated("Certified"))
            # A changed selector, SLOAD, projection, or jump must be rejected
            # before any symbolic path expansion on the supplied data.
            with patch("segments.segment", side_effect=AssertionError("unexpected expansion")):
                for pc in range(first, link.pc(308)):
                    altered = bytearray(raw)
                    altered[pc] ^= 1
                    with self.assertRaisesRegex(ValueError, "getter (body|header)"):
                        specialize("ViewPaths", "", link, altered)

    def test_zero_suffix_guard(self):
        from stable_views import specialize
        # issued36() hashes to 0x9cc08a00. A three-byte input would satisfy
        # the selector equality alone because CALLDATALOAD right-pads zeros.
        row = Getter(3, "issued36", "shares", "uint256", 0x9cc08a00)
        for getters, extra in (
                ((row,), 28),
                ((replace(row, field="provider", output="address"),), 24),
                ((OWNER, row, replace(SHARES, index=12)), 70)):
            link = replace(LINK, getters=getters)
            raw = assemble(link)["stable.runtime"]
            self.assertEqual(len(raw), len(self.images["stable.runtime"]) + extra)
            guard = raw.index(bytes.fromhex("5b639cc08a0018")) + 7
            self.assertEqual(raw[guard:guard+5], bytes.fromhex("6004361017"))
            methods = specialize("Methods", "", link, raw)[1]
            self.assertIn("import Hence.Proof.SizedRouter", methods)
            self.assertIn("Proof.Router.compact", methods)
            paths = specialize("Paths", "", link, raw)[1]
            self.assertIn("Proof.Router.sizedFailure", paths)
            self.assertIn("flag (i.data.length < 4)", paths)
            altered = bytearray(raw)
            altered[guard+1] = 3
            with self.assertRaisesRegex(ValueError, "getter header"):
                specialize("ViewPaths", "", link, altered)

    def test_scalar_view_rejections(self):
        import stable
        for bad in [replace(OWNER, name="seed"), replace(OWNER, index=11),
                    replace(OWNER, selector=0x95564837), replace(OWNER, selector=1 << 32),
                    replace(OWNER, field="reserve"), replace(OWNER, output="uint256")]:
            with self.assertRaises(ValueError):
                stable.dispatch((bad,))
        with self.assertRaises(ValueError):
            stable.dispatch((SHARES, OWNER))

    def test_all_route_orders(self):
        import stable
        from stable_proof import route_costs
        baseline = self.images["stable.runtime"]
        self.assertEqual(stable.schedule({})[0], tuple(PAIRS))
        self.assertEqual(assemble(LINK, weights={"swap" + p: 1 for p in PAIRS}), self.images)
        for weights in ({"seed": 1}, {"swapBA": -1}, {"swapAB": True}, {"swapAX": 2}):
            with self.assertRaises(ValueError):
                assemble(LINK, weights=weights)
        seen = set()
        for order, _, _ in stable.schedules():
            weights = {"swap" + order[0]: 10, "swap" + order[1]: 1}
            code = assemble(LINK, weights=weights)["stable.runtime"]
            seen.add(code)
            self.assertEqual(len(code), len(baseline))
            with patch("stable.schedule", side_effect=AssertionError("verifier used generator")):
                self.assertEqual(route_costs(LINK, code), {p: 35 + 4*i for i, p in enumerate(order)})
            altered = bytearray(code)
            altered[code.rindex(LINK.a.to_bytes(20, "big"), 0, LINK.pc(548)) + 19] ^= 1
            with self.assertRaisesRegex(ValueError, "asset permutation"):
                route_costs(LINK, altered)
        self.assertIn(baseline, seen)
        self.assertEqual(len(seen), 12)

    def test_bytes(self):
        code = self.images["stable.runtime"]
        self.assertEqual(prices(self.images["stable.creation"], code), (391,83188,457779))
        self.assertNotEqual(self.images["token.runtime"], self.images["six.runtime"])
        bad = bytearray(code)
        bad[LINK.pc(167)] = 0
        with self.assertRaises(ValueError):
            permutation(LINK, bad, "AB", 167)
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name in ("stable.creation", "token.runtime", "six.creation"):
                altered = dict(self.images)
                altered[name] = altered[name][:-1]
                with self.assertRaises(ValueError):
                    write(folder, LINK, altered, ORIGIN)
            altered = dict(self.images)
            altered["six.runtime"] = self.images["token.runtime"]
            with self.assertRaises(ValueError):
                write(folder, LINK, altered, ORIGIN)

    def test_audit(self):
        with TemporaryDirectory() as tmp:
            def audit(out):
                record(Path(tmp), LINK, self.images, ORIGIN, {"StableLink"}, out, "")
            with self.assertRaisesRegex(ValueError, "incomplete root"):
                audit("")
            out = "".join(f"'{r}' depends on axioms: [propext]\n" for r in roots(ORIGIN))
            with self.assertRaisesRegex(ValueError, "unexpected axiom"):
                audit(out.replace("propext", "sorryAx", 1))
            with self.assertRaisesRegex(ValueError, "incomplete replay"):
                audit(out)

    def test_supplied_package_is_data(self):
        with TemporaryDirectory() as tmp, patch("link_stable.locate", return_value=LINK), \
                patch("link_stable.run", side_effect=AssertionError("unexpected execution")):
            folder = Path(tmp)/"test"
            folder.mkdir()
            modules = write(folder, LINK, self.images, ORIGIN)
            self.assertEqual(set(modules), {".".join(k.with_suffix("").parts)
                             for k in files(folder) if k.suffix == ".lean"})
            for f in ("StableLink.lean", "lakefile.toml", "link.hence", "token.runtime.hex"):
                path = folder / f
                data = path.read_bytes()
                path.write_bytes(data[:-3] + b"ef\n" if f.endswith(".hex") else data+b"\n")
                with self.assertRaises(ValueError):
                    process(ORIGIN, folder, True)
                path.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
