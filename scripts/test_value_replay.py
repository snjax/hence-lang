"""Exercise the closed input boundary for the two historical workloads."""
import json
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from fixed_project_replay import gas_column
from value_replay import descendants
from verify_market import IMAGES
from service_receipts import ROOT, ROLES, Replay, original, read_images
from verify_three_pool import receipts, trace_binding

sys.path.insert(0, str(ROOT / "bench"))
import anvil_history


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

    def test_failed_receipts(self):
        for folder, name, failures, with_success in (
                (MARKET, "Market", 86, 44), (MARKET / "v1", "V1", 85, 44),
                (POOL, "ThreePool", 4, 1), (POOL / "access", "ThreePool", 4, 1)):
            with self.subTest(folder=folder):
                rows = list(map(json.loads, (folder / "history.jsonl").read_text().splitlines()))
                table = (folder / "gas.tsv").read_bytes()
                used = gas_column(table, name, len(rows))
                self.assertEqual(anvil_history.serialize(rows, used, name)["gas.tsv"].encode(), table)
                failed = [i for i, row in enumerate(rows) if not row["ok"]]
                self.assertEqual(len(failed), failures)
                self.assertEqual(sum(any(c["error"] is None for c in anvil_history.descendants(rows[i]))
                                     for i in failed), with_success)
                for i in failed:
                    row = rows[i]
                    self.assertIsNotNone(row["error"])
                    self.assertEqual(row["logs"], [])
                    # ThreePool records neither balances nor prices. Its exporter
                    # checks them against the node before comparing both archives.
                    if name != "ThreePool":
                        self.assertGreater(i, 0)
                        anvil_history.check_rollback(row, used[i], row["effectiveGasPrice"],
                                                     rows[i-1]["balances"], row["balances"])

    def test_rollback_mutations(self):
        replay = Replay(MARKET, ROLES, "Market", self.images)
        # Preserve total ETH while letting a successful child's payment escape.
        (i, child), = [(i, c) for i, r in enumerate(replay.rows) if not r["ok"]
                       for c in anvil_history.descendants(r) if c["value"] and c["error"] is None]
        row = replay.rows[i]
        used, price = replay.used[i], row["effectiveGasPrice"]
        before, after = replay.rows[i-1]["balances"], row["balances"]
        leaked = after.copy()
        leaked[child["from"]] -= child["value"]
        leaked[child["to"]] += child["value"]
        token = next(c["to"] for c in anvil_history.descendants(row)
                     if c["to"] not in (row["from"], row["to"]))
        stray = after.copy()
        stray[token] += 1
        for gas, rate, balances in ((used + 1, price, after), (used, price + 1, after),
                                    (used, price, leaked), (used, price, stray)):
            with self.assertRaisesRegex(ValueError, "rollback balance mismatch"):
                anvil_history.check_rollback(row, gas, rate, before, balances)
        with self.assertRaisesRegex(ValueError, "without logs"):
            anvil_history.check_rollback(dict(row, logs=replay.rows[0]["logs"]), used, price, before, after)
        partial = [dict(book) for book in (before, after)]
        for book in partial:
            del book[token]
        with self.assertRaisesRegex(ValueError, "incomplete balance coverage"):
            anvil_history.check_rollback(row, used, price, *partial)

    def test_access_lists(self):
        # Exercise both parsers on the real V1 histories with fresh digests.
        # Lean checks the gas after the access list has been encoded.
        def write(profile, creation_access, call_access):
            source, target = MARKET / profile, self.folder / profile
            target.mkdir(exist_ok=True)
            rows = list(map(json.loads, (source / "history.jsonl").read_text().splitlines()))
            create, call = [next(t for t in rows if t["type"] == op) for op in ("CREATE", "CALL")]
            create["accessList"], call["accessList"] = creation_access, call_access
            data = "\n".join(map(json.dumps, rows)).encode()
            meta = json.loads((source / "inputs.json").read_bytes())
            meta["sha256"] = sha256(data).hexdigest()
            (target / "inputs.json").write_text(json.dumps(meta))
            (target / "history.jsonl").write_bytes(data)
            (target / "gas.tsv").write_bytes((source / "gas.tsv").read_bytes())
            return create["index"] - 1, call["index"] - 1

        address = f"0x{170:040x}"
        entries = [dict(address=address, storageKeys=[f"0x{x:064x}" for x in (3, 3, 1)]),
                   dict(address=address, storageKeys=[])]
        create, call = write("", entries, entries)
        market = Replay(self.folder, ROLES, "Market", self.images)
        suffix = ", [(170, [3, 3, 1]), (170, [])]⟩"
        self.assertTrue(market.steps[create].endswith(suffix))
        self.assertTrue(market.steps[call].endswith(suffix))
        self.assertTrue(market.steps[create + 1].endswith(", []⟩"))
        upper = [dict(e, address=f"0x{170:040X}") for e in entries]
        write("v1", upper, upper)
        declarations, _ = original(self.folder, self.images, market)
        self.assertEqual(declarations.count(suffix), 2)
        fewer_keys = [dict(entries[0], storageKeys=entries[0]["storageKeys"][1:]), entries[1]]
        for index, deploy, invoke in ((create, entries[::-1], entries), (call, entries, entries[:1]),
                                      (call, entries, fewer_keys)):
            write("v1", deploy, invoke)
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, f"unaligned transactions at {index+1}"):
                original(self.folder, self.images, market)
        write("v1", [], [])
        original(self.folder, self.images, Replay(MARKET, ROLES, "Market", self.images))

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
        for frame in (root, child):
            for invalid in ([], None):
                frame["accessList"] = invalid
                with self.assertRaisesRegex(ValueError, "accessList"):
                    list(descendants([root], (a,), {a, b}))
                del frame["accessList"]

    def test_malformed_transcript(self):
        # Recompute the file digests so every inner validation is exercised.
        for case in ("duplicate", "order", "timestamp", "balance", "undeclared", "caller",
                     "gas", "limit", "role", "kind", "nested", "null-access", "bad-key"):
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
                elif case == "null-access":
                    rows[0]["accessList"] = None
                elif case == "bad-key":
                    t["accessList"] = [dict(address=t["to"], storageKeys=["0x01"])]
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
