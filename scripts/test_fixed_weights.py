"""Check profile-guided Fixed routing. FIXED_LEAN=1 and FIXED_ANVIL=1 opt into live replay."""
from collections import Counter
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from test_fixed_dispatch import ROOT, TAGS, SHORT, SKEW, getters
from auto_tune import sandbox
from backend import constructor, fixed_dispatch, fixed_updates
from backend.fixed_update_image import compile_runtime
import hence_alpha as hence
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
        # At 100 calls the same order wins, but the cheap exit layout
        # shares loads. At 10000 calls the extra inline bytes pay off.
        compact = getters(tags, call_weights=skewed)
        self.assertEqual(compact.dispatch_tags, out.dispatch_tags)
        self.assertLess(len(compact.code), len(out.code))
        self.assertEqual(compact, getters(tags, match_code=compact.code))
        self.assertEqual(out, getters(tags, expected_calls=10000,
                                      call_weights={name: 3*w for name, w in reversed(skewed.items())}))
        baseline = getters(tags, expected_calls=100)
        self.assertEqual(compact.arms, baseline.arms)
        self.assertEqual(compact.code[compact.code[3]:], baseline.code[baseline.code[3]:])
        self.assertEqual(compact.code.count(0), baseline.code.count(0))
        self.assertEqual([row[0] for row in out.route_arms], list(out.dispatch_tags))
        # Omitted names receive zero mass. A large implied total changes layout.
        broad = {f"g{i}": 1000 for i in range(8)}
        self.assertEqual(getters(tags, call_weights=broad), getters(tags, expected_calls=8000))
        self.assertEqual(getters(tags, expected_calls=0, call_weights=broad).encoding, "linear8")

    def test_chains(self):
        tags = range(1, 11)
        opts = {f"g{i}": 4 if i < 5 else 3 for i in range(10)}
        base = getters(tags, expected_calls=275)
        hot = getters(tags, expected_calls=275, call_weights=opts)
        self.assertEqual((hot.mode, hot.encoding), (5, "absolute"))
        self.assertEqual(hot.dispatch_tags, (5, 4, 3, 2, 1, 10, 9, 8, 7, 6))
        self.assertEqual(hot.arms, base.arms)
        self.assertEqual(hot, getters(tags, match_code=hot.code))
        self.assertEqual(sorted(hot.code), sorted(base.code))
        prices = [fixed_dispatch.hits(r.dispatch_tags, r.mode, r.encoding,
                                      {i+1: opts[f"g{i}"] for i in range(10)}) for r in (base, hot)]
        self.assertEqual(prices[0] - prices[1], 110)
        # Even a valid order hint does not authorise changes to selectors or destinations.
        pc = hot.code[11]
        for offset in (pc+6, pc+10):
            bad = bytearray(hot.code)
            bad[offset] ^= 1
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                getters(tags, match_code=bytes(bad))

    def test_small(self):
        for n in range(1, 4):
            tags = range(1, n+1)
            out = getters(tags, call_weights={"g0": 1})
            self.assertEqual(out.dispatch_tags[0], 1)
            self.assertEqual(out, getters(tags, match_code=out.code))
            # The weighted order changes only the routing bytes within
            # the same exit layout. Low volume can share the final load.
            self.assertEqual(out.arms, getters(tags, expected_calls=0).arms)
            hot = getters(tags, call_weights={"g0": 10000})
            self.assertEqual(hot.arms, getters(tags).arms)

    def test_exit_weights(self):
        # Both forecasts have the same volume. The first physical getter
        # reaches the shared block directly, the second needs a jump.
        tags = (1, 2)
        compact = getters(tags, call_weights={"g0": 100})
        inline = getters(tags, call_weights={"g1": 100})
        self.assertLess(len(compact.code), len(inline.code))
        self.assertEqual(getters(tags, match_code=compact.code), compact)
        self.assertEqual(getters(tags, match_code=inline.code), inline)

    def test_miss_forecasts(self):
        # Same hit order. Unknown selectors can tip both break-even points.
        tags = range(1, 11)
        mixed = {**{f"g{i}": 3 for i in range(10)}, "0x00000000": 7}
        for n, before, after in ((200, "high", 6), (275, 5, "low")):
            self.assertEqual(getters(tags, expected_calls=n).mode, before)
            image = getters(tags, expected_calls=n, call_weights=mixed)
            self.assertEqual(image.mode, after)
            self.assertEqual(getters(tags, match_code=image.code), image)
        # Equal miss counts, different chains. Tag 0xff avoids the occupied
        # low buckets but costs two comparisons with the compact table.
        for selector, mode in (("0x00000000", 8), ("0x000000ff", "low")):
            image = getters(range(1, 16), call_weights={selector: 275})
            self.assertEqual(image.mode, mode)
            self.assertEqual(getters(range(1, 16), match_code=image.code), image)

    def test_nonuniform_winner(self):
        tags = range(1, 14)
        hot = getters(tags, call_weights={f"g{i}": n for i, n in enumerate(SKEW)})
        self.assertEqual(hot.mode, 8)
        self.assertEqual(getters(tags, match_code=hot.code), hot)

    def test_cli_weights(self):
        self.assertIsNone(hence.method_weights(None))
        self.assertEqual(hence.method_weights(["sellX=0", "sellY=3"]), {"sellX": 0, "sellY": 3})
        self.assertEqual(hence.method_weights(["0xDEad0000=123"]), {"0xdead0000": 123})
        for entries in (["a=2", "a=3"], ["b"], ["a=0"], ["a=-2"], ["=2"], ["a=1.2"], ["a=1=2"],
                        ["0x1234567=1"], ["0x123456789=1"], ["0x1234zzzz=3"],
                        ["0xabcdABCF=2", "0xABCDabcf=3"]):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                hence.method_weights(entries)

    def test_bad_weights(self):
        for weights in ({}, {"g0": 0}, {"none": 1}, {"g0": -1}, {"g2": True},
                        {"g3": 1.5}, {"g0": 1, "g1": "2"}, [1, 2, 3, 4]):
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                getters(TAGS, call_weights=weights)
        for extra in ({}, {"g0": 3}):
            with self.assertRaisesRegex(ValueError, "known method"):
                getters(TAGS, call_weights={**extra, f"0x{TAGS[0]:08x}": 1})
        with self.assertRaisesRegex(ValueError, "known method"):
            getters([0x12345600], call_weights={"0x12345600": 1})
        with self.assertRaisesRegex(ValueError, "duplicate selector"):
            getters(TAGS, call_weights={"0xabcdABCF": 2, "0xABCDabcf": 3})
        for count in (65, 66):
            with self.assertRaisesRegex(ValueError, "1–64"):
                getters(range(count), call_weights={"g0": 1})

    def test_indexed_forecasts(self):
        for count in (23, 32, 40, 64):
            with self.subTest(count=count):
                tags = list(range(1, count + 1))
                default = getters(tags)
                compact = getters(tags, expected_calls=0)
                mix = {"g0": 9, "g2": 3, "0x000000ff": 1}
                hot = getters(tags, expected_calls=10000, call_weights=mix)
                self.assertLess(fixed_dispatch.deployment(compact.code, None),
                                fixed_dispatch.deployment(default.code, None))
                self.assertEqual(getters(tags, match_code=default.code), default)
                for image in (compact, hot):
                    self.assertIn(image.encoding, ("indexed", "absolute"))
                    self.assertEqual(image, getters(tags, match_code=image.code))
                    self.assertCountEqual(image.dispatch_tags, tags)
                bad = bytearray(hot.code)
                bad[11] ^= 1  # the table is rebuilt from local selectors
                with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                    getters(tags, match_code=bytes(bad))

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
            for action, options in (("build", ["--call-weight", "move=6", "--call-weight", "appoint=3",
                                               "--call-weight", "0xffffffff=1"]),
                                    ("verify", [])):
                subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", action, source, target,
                                "--engine", "fixed", *options], cwd=ROOT, check=True)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Anvil receipts")
    def test_weighted_savings(self):
        # Compare the previous winning modes with the full search. Use the
        # same orders within each bucket and actual Cancun deployment gas.
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for tags, counts, previous, delta in (
                (range(1, 14), dict(enumerate(SKEW, 1)), 7, (-864, 2200)),
                (SHORT, {0xf8000001: 2000}, "low", (0, 68000)),
            ):
                names = {t: f"g{i}" for i, t in enumerate(tags)}
                weights = {names.get(t, f"0x{t:08x}"): n for t, n in counts.items()}
                variants = fixed_dispatch.alternatives

                def restrict(*args, **kwargs):
                    return (image for image in variants(*args, **kwargs)
                            if image[1] == previous and image[3] == "absolute")

                with patch.object(fixed_dispatch, "alternatives", restrict):
                    before = getters(tags, call_weights=weights)
                after = getters(tags, call_weights=weights)
                costs = []
                for image in (before, after):
                    init = constructor.creation(image.code, types=[], bindings=[])
                    tx = rpc.send(dict(base, data="0x"+init.hex()))
                    self.assertEqual(tx["status"], "0x1")
                    cost = 0
                    for tag, count in counts.items():
                        receipt = rpc.send(dict(base, to=tx["contractAddress"], data=f"0x{tag:08x}"))
                        self.assertEqual(receipt["status"], "0x1" if tag in tags else "0x0")
                        cost += count * int(receipt["gasUsed"], 16)
                    costs.append((int(tx["gasUsed"], 16), cost))
                self.assertEqual(tuple(x - y for x, y in zip(*costs)), delta)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Anvil receipts")
    def test_miss_receipts(self):
        # Keep calldata fixed when comparing layouts. The intrinsic cost,
        # lock probe and matched body or rejection should stay constant.
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for count in (10, 15, 24, 64):
                tags = range(1, count + 1)
                common = {}
                for n, extra in ((0, None), (275, None), (10000, {"0x000000ff": 1})):
                    out = getters(tags, expected_calls=n, call_weights=extra)
                    init = constructor.creation(out.code, types=[], bindings=[])
                    tx = rpc.send(dict(base, data="0x"+init.hex()))
                    self.assertEqual(tx["status"], "0x1")
                    for raw in ("", "12", "1234", "123456", "ffffffff", "ffffffe1", "00000001"):
                        tag = int(raw.ljust(8, "0"), 16)
                        call = dict(base, to=tx["contractAddress"], data="0x"+raw)
                        receipt = rpc.send(call)
                        self.assertEqual(receipt["status"], "0x1" if tag in tags else "0x0")
                        predicted = fixed_dispatch.routing(out.dispatch_tags, out.mode, out.encoding,
                                                           Counter([tag]))
                        rest = int(receipt["gasUsed"], 16) - predicted
                        self.assertEqual(common.setdefault(raw, rest), rest, (count, n, raw))

    def test_private_snapshot_order(self):
        # Replay the race deterministically. A mined receipt can be visible
        # while the discarded nonce is still reserved by the Anvil pool.
        with patch.object(sys, "path", [str(ROOT / "experiment/erc20"), *sys.path]):
            import chain
        rpc = chain.RPC(0, serial=True)
        pending = {"result": {"pending": "0x1", "queued": "0x0"}}
        queued = {"result": {"pending": "0x0", "queued": "0x1"}}
        idle = {"result": {"pending": "0x0", "queued": "0x0"}}
        with patch.object(rpc, "request", side_effect=[pending, queued, idle, {"result": True}]) as request:
            self.assertIs(rpc.call("evm_revert", "0x7"), True)
            self.assertEqual([(c.args[0]["method"], c.args[0]["params"]) for c in request.call_args_list],
                             [("txpool_status", ())] * 3 + [("evm_revert", ("0x7",))])
        # Never ignore stuck transactions, clear them, or retry a failed RPC.
        with patch.object(rpc, "request", return_value=pending) as request, \
                patch.object(chain.time, "monotonic", side_effect=[0, 11]):
            with self.assertRaisesRegex(TimeoutError, "pending"):
                rpc.call("evm_revert", "0x7")
            self.assertEqual(request.call_count, 1)
        with patch.object(rpc, "request", return_value={"error": {"code": -32601}}) as request:
            with self.assertRaisesRegex(RuntimeError, "txpool_status"):
                rpc.call("evm_revert", "0x7")
            self.assertEqual(request.call_count, 1)
        with patch.object(rpc, "request", return_value={"error": {"code": -32003}}) as request:
            with self.assertRaisesRegex(RuntimeError, "-32003"):
                rpc.send({"from": "0x1", "nonce": "0x0"})
            self.assertEqual(request.call_count, 1)
        # Other clients may share a node with unrelated transactions.
        shared = chain.RPC(0)
        with patch.object(shared, "request", return_value={"result": False}) as request:
            self.assertIs(shared.call("evm_revert", "0x7"), False)
            self.assertEqual(request.call_count, 1)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Anvil receipts")
    def test_private_node_nonce(self):
        with sandbox() as (rpc, isolated, _):
            sender, receiver = rpc.call("eth_accounts")[:2]
            tx = {"from": sender, "to": receiver, "gas": hex(100_000)}

            def check(nonce, *, explicit=False):
                # Check the outgoing RPC even when Anvil happens to choose
                # the right nonce by itself after the sandbox gas probe.
                with patch.object(rpc, "call", wraps=rpc.call) as calls:
                    receipt = rpc.send(dict(tx, nonce=nonce) if explicit else tx)
                self.assertEqual(receipt["status"], "0x1")
                sent = [c.args[1] for c in calls.call_args_list if c.args[0] == "eth_sendTransaction"]
                self.assertEqual(sent, [dict(tx, nonce=nonce)])
                reads = [c.args for c in calls.call_args_list if c.args[0] == "eth_getTransactionCount"]
                self.assertEqual(reads, [] if explicit else [("eth_getTransactionCount", sender, "latest")])
                self.assertNotIn("nonce", tx)

            with isolated(rpc):
                check("0x0")
                check("0x1", explicit=True)
                rpc.call("anvil_setNonce", sender, "0x8")
                check("0x8")
            # Alternate different transactions with the same restored
            # nonce. The receipt and the charged gas must belong to this run.
            for data, gas in (("0x", 21000), ("0x01", 21016)) * 4:
                with isolated(rpc):
                    receipt = rpc.send(dict(tx, data=data))
                    self.assertEqual((receipt["blockNumber"], int(receipt["gasUsed"], 16)), ("0x1", gas))
                self.assertEqual(rpc.call("txpool_status"), {"pending": "0x0", "queued": "0x0"})
            check("0x0")

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Anvil receipts")
    def test_chain_receipts(self):
        tags = list(range(1, 11))
        weights = {f"g{i}": 4 if i < 5 else 3 for i in range(10)}
        images = [getters(tags, expected_calls=275, call_weights=w) for w in (None, weights)]
        totals = []
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for image in images:
                init = constructor.creation(image.code, types=[], bindings=[])
                tx = rpc.send(dict(base, data="0x"+init.hex()))
                self.assertEqual(tx["status"], "0x1")
                target = dict(base, to=tx["contractAddress"])
                paid = 0
                for i, tag in enumerate(tags):
                    call = dict(target, data=f"0x{tag:08x}")
                    receipt = rpc.send(call)
                    self.assertEqual(receipt["status"], "0x1")
                    paid += int(receipt["gasUsed"], 16) * weights[f"g{i}"]
                for bad in ("0x", "0x000000", "0x0000000b"):
                    self.assertEqual(rpc.query(dict(target, data=bad)), (False, "0x"))
                totals.append((int(tx["gasUsed"], 16), paid))
        self.assertEqual(totals[0][0], totals[1][0])
        self.assertEqual(totals[0][1] - totals[1][1], 110)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Anvil receipts")
    def test_receipts(self):
        tags = [0x12345600, *TAGS]
        counts = [9, 3, 1, 0, 1]
        names = {f"g{i}": w for i, w in enumerate(counts)}
        weights = dict(zip(tags, counts, strict=True))
        plan = dict(types=[], bindings=[(i, "lit", i+1) for i in range(len(tags))])
        prices = []
        with sandbox() as (rpc, _, _):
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
