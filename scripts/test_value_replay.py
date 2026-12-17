"""Exercise the closed input boundary for the two historical workloads."""
import json
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from value_replay import descendants
from verify_market import IMAGES
from service_receipts import ROOT, ROLES, Replay, original, read_images
from verify_three_pool import receipts, trace_binding


RESULTS = ROOT / "bench/results"
MARKET = RESULTS / "v1-market/replay"
POOL = RESULTS / "three_pool"


class Workloads(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        files = {name: b"0x" + (ROOT / "backend" / f"market.{name}").read_bytes() for name in IMAGES}
        cls.images = read_images(files, MARKET)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)

    def test_comparison(self):
        replay = Replay(MARKET, ROLES, "Market", self.images)
        self.assertEqual((len(replay.steps), replay.nested, replay.gas), (173, 190, 8162608))
        _, summary = original(MARKET, self.images, replay)
        self.assertEqual(summary, "{ deploy := ⟨5, 2038253, 6021779⟩, calls := ⟨167, 6103077, 6492775⟩, "
                                  "regressions := [42, 43], differences := [173] }")
        replay.rows[-1]["timestamp"] += 1
        with self.assertRaisesRegex(ValueError, "unaligned"):
            original(MARKET, self.images, replay)

    def test_byte_binding(self):
        wrong = [(self.images[0][0], self.images[0][1] + b"\0"), *self.images[1:]]
        with self.assertRaisesRegex(ValueError, "bytecode"):
            Replay(MARKET, ROLES, "Market", wrong)

    def test_recursive_receipt(self):
        # The EVM checker decides whether this recursion really occurred.
        a, b = ("0x" + x * 20 for x in ("aa", "bb"))
        root = {"type": "STATICCALL", "from": a, "to": b, "gas": 10000,
                "gasUsed": 3000, "input": "0x", "output": "0x", "value": 0,
                "error": None, "children": []}
        child = dict(root, **{"from": b, "to": a, "gas": 200, "gasUsed": 120})
        root["children"] = [child]
        parent, nested = descendants([root], (a,), {a, b})
        self.assertTrue(parent.endswith(", 1⟩"))
        self.assertTrue(nested.endswith(", 2⟩"))

    def test_malformed_transcript(self):
        # Recompute the file digests so every inner validation is exercised.
        for case in ("duplicate", "order", "timestamp", "balance", "undeclared", "caller",
                     "gas", "limit", "role", "kind", "nested"):
            with self.subTest(case=case):
                meta = json.loads((MARKET / "inputs.json").read_text())
                rows = list(map(json.loads, (MARKET / "history.jsonl").read_text().splitlines()))
                gas = (MARKET / "gas.tsv").read_bytes()
                t = next(r for r in rows if r["children"])
                c = t["children"][0]
                if case == "duplicate":
                    meta["addresses"]["poolB"] = meta["addresses"]["poolA"]
                elif case == "order":
                    meta["deployOrder"].reverse()
                elif case == "timestamp":
                    del t["timestamp"]
                elif case == "balance":
                    t["balances"][t["from"]] = "0 + 1"
                elif case == "undeclared":
                    c["to"] = "0x" + "ff" * 20
                elif case == "caller":
                    c["from"] = t["from"]
                elif case == "gas":
                    gas = gas.replace(b"231713", b"231714", 1)
                elif case == "limit":
                    c["gasUsed"] = c["gas"] + 1
                elif case == "role":
                    t["role"] = "absent"
                elif case == "kind":
                    c.update(type="STATICCALL", value=1)
                elif case == "nested":
                    meta["nested"] += 1
                data = "\n".join(map(json.dumps, rows)).encode()
                meta.update(sha256=sha256(data).hexdigest(), gasSha256=sha256(gas).hexdigest())
                (self.folder / "inputs.json").write_text(json.dumps(meta))
                (self.folder / "history.jsonl").write_bytes(data)
                (self.folder / "gas.tsv").write_bytes(gas)
                with self.assertRaises(ValueError):
                    Replay(self.folder, ROLES, "Market", self.images)

    def test_pool(self):
        history = receipts(POOL)
        self.assertEqual((len(history.steps), sum(history.used)), (64, 6117185))
        _, definitions, statement, _ = trace_binding(history)
        self.assertIn("ProjectReplay.binds DSL.ThreePool.init ThreePool.peerAddresses", statement)
        self.assertIn("LeafReplay.firstDivergence [lpModel, ServiceTrace.projectToken 1 trace0]", statement)
        self.assertIn("ServiceTrace.projectToken 1 ts]", definitions)
        self.assertIn("JournalReplay.divergence journalClient journalModels deployment journalInputs = none", statement)
        data = (POOL / "history.jsonl").read_text()
        rows = list(map(json.loads, data.splitlines()))
        del rows[5]["timestamp"]
        path = self.folder / "history.jsonl"
        path.write_text("\n".join(map(json.dumps, rows)))
        with self.assertRaisesRegex(ValueError, "timestamp"):
            receipts(self.folder)
        path.write_text(data)
        gas = (POOL / "gas.tsv").read_bytes().splitlines(keepends=True)
        (self.folder / "gas.tsv").write_bytes(b"".join(gas[:-1]))
        with self.assertRaisesRegex(ValueError, "length"):
            receipts(self.folder)


if __name__ == "__main__":
    unittest.main()
