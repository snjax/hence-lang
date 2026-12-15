"""Check profile-guided Fixed routing. FIXED_LEAN=1 and FIXED_ANVIL=1 opt into live replay."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from test_fixed_dispatch import ROOT, TAGS, getters
from backend import constructor, fixed_dispatch, fixed_updates
from backend.fixed_update_image import compile_runtime
import fem
import subprocess


class WeightedDispatch(unittest.TestCase):
    def test_forecasts(self):
        tags = range(1, 11)
        uniform = {f"g{i}": 9 for i in range(10)}
        for n in (0, 100, 275, 10000):
            old = getters(tags, expected_calls=n)
            self.assertEqual(getters(tags, expected_calls=n, call_weights=uniform), old)
        # For many hot calls a single comparison beats even a perfect table.
        skewed = {"g0": 90, "g2": 5, "g5": 5}
        out = getters(tags, expected_calls=10000, call_weights=skewed)
        self.assertEqual(out.encoding, "linear8")
        self.assertEqual(out.dispatch_tags, (1, 6, 3, 10, 9, 8, 7, 5, 4, 2))
        self.assertEqual(out, getters(tags, match_code=out.code))
        self.assertEqual(out, getters(tags, call_weights=skewed))
        self.assertEqual(out, getters(tags, expected_calls=10000,
                                      call_weights={name: 3*w for name, w in reversed(skewed.items())}))
        baseline = getters(tags, expected_calls=100)
        self.assertEqual(out.arms, baseline.arms)
        self.assertEqual(out.code[out.code[3]:], baseline.code[baseline.code[3]:])
        self.assertEqual(out.code.count(0), baseline.code.count(0))
        self.assertEqual([row[0] for row in out.route_arms], list(out.dispatch_tags))
        # Omitted names receive zero mass. A large implied total changes layout.
        broad = {f"g{i}": 1000 for i in range(8)}
        self.assertEqual(getters(tags, call_weights=broad), getters(tags))
        self.assertEqual(getters(tags, expected_calls=0, call_weights=broad).encoding, "linear8")

    def test_cli_weights(self):
        self.assertIsNone(fem.method_weights(None))
        self.assertEqual(fem.method_weights(["sellX=0", "sellY=3"]), {"sellX": 0, "sellY": 3})
        for entries in (["a=2", "a=3"], ["b"], ["a=0"], ["a=-2"], ["=2"], ["a=1.2"], ["a=1=2"]):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                fem.method_weights(entries)

    def test_bad_weights(self):
        for weights in ({}, {"g0": 0}, {"none": 1}, {"g0": -1}, {"g2": True},
                        {"g3": 1.5}, {"g0": 1, "g1": "2"}, [1, 2, 3, 4]):
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                getters(TAGS, call_weights=weights)
        for count in (3, 11):
            with self.assertRaisesRegex(ValueError, "4–10"):
                getters(range(count), call_weights={"g0": 1})

    def test_wide_and_short(self):
        # Include a guarded three-byte alias. The first body pushes later
        # destinations past 255, independently of the comparison order.
        tags = [*TAGS[:3], 0x12340000]
        actions = [dict(name=f"f{i}", selector=t, types=["uint256"] * (1 + i), tests=[],
                        writes=[[j, ["arg", 0]] for j in range(40 if i == 0 else 1)], logs=[])
                   for i, t in enumerate(tags)]
        updates = fixed_updates.Updates(actions)
        out = compile_runtime(updates, call_weights={"f3": 3, "f1": 2})
        self.assertEqual(out.encoding, "linear16")
        self.assertEqual(out.action_indices, (0, 1, 2, 3))
        self.assertEqual([a[3] for a in out.route_arms], [132, 68, 36, 100])
        self.assertEqual(out.route_arms[0], out.arms[3])
        self.assertEqual(int.from_bytes(out.code[18:20], "big"), out.arms[3][1]-8)
        self.assertEqual(compile_runtime(updates, match_code=out.code), out)
        # Neither swapping selectors alone nor tampering with a jump, a
        # short-input guard, or a method body is a valid rearrangement.
        for pc in (3, 12, 19, out.arms[3][1]-6, out.arms[1][2]):
            bad = bytearray(out.code)
            bad[pc] ^= 1
            with self.subTest(pc=pc), self.assertRaisesRegex(ValueError, "differs"):
                compile_runtime(updates, match_code=bytes(bad))
        swapped = bytearray(out.code)
        swapped[12:16], swapped[23:27] = swapped[23:27], swapped[12:16]
        with self.assertRaisesRegex(ValueError, "differs"):
            compile_runtime(updates, match_code=bytes(swapped))

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for package replay")
    def test_independent_replay(self):
        source = ROOT / "examples/fixed/Buckets.lean"
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / "weighted"
            for action, options in (("build", ["--call-weight", "move=6", "--call-weight", "appoint=3"]),
                                    ("verify", [])):
                subprocess.run([sys.executable, "-B", "scripts/fem.py", action, source, target,
                                "--engine", "fixed", *options], cwd=ROOT, check=True)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Anvil receipts")
    def test_receipts(self):
        sys.path.insert(0, str(ROOT / "experiment/erc20"))
        import chain
        tags = [0x12345600, *TAGS]
        counts = [9, 3, 1, 0, 1]
        names = {f"g{i}": w for i, w in enumerate(counts)}
        weights = dict(zip(tags, counts, strict=True))
        plan = dict(types=[], bindings=[(i, "lit", i+1) for i in range(len(tags))])
        prices = []
        with chain.anvil() as rpc:
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for out in (getters(tags, expected_calls=100), getters(tags, call_weights=names), getters(tags)):
                init = constructor.creation(out.code, **plan)
                tx = rpc.send(dict(base, data="0x"+init.hex()))
                self.assertEqual(tx["status"], "0x1")
                total = 0
                for i, tag in enumerate(tags):
                    call = dict(base, to=tx["contractAddress"], data=f"0x{tag:08x}")
                    self.assertEqual(rpc.query(call), (True, f"0x{i+1:064x}"))
                    txr = rpc.send(call)
                    self.assertEqual(txr["status"], "0x1")
                    total += counts[i] * int(txr["gasUsed"], 16)
                self.assertEqual(rpc.query(dict(call, data="0x123456")), (False, "0x"))
                predicted = fixed_dispatch.hits(out.dispatch_tags, out.mode, out.encoding, weights)
                prices.append((int(tx["gasUsed"], 16), total, total-predicted))
        self.assertEqual(len({p[2] for p in prices}), 1)
        self.assertEqual(prices[0][0], prices[1][0])
        for i in (0, 2):
            self.assertLess(prices[1][1], prices[i][1])


if __name__ == "__main__":
    unittest.main()
