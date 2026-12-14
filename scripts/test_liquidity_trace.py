"""Fast tests of the Liquidity trace format and its receipt comparisons."""
import copy
import json
import unittest

import liquidity_trace as trace


class Trace(unittest.TestCase):
    def setUp(self):
        self.example = json.loads((trace.ROOT / "examples/liquidity/traders.json").read_text())

    def test_generate(self):
        text = trace.source(self.example)
        self.assertEqual(text.count("    packet "), 19)
        self.assertIn("packet 302 256 (header .swapA).selector [30, 1]", text)
        self.assertIn("packet 303 40 (Token.header .approve).selector [256, 50]", text)
        self.assertIn("theorem ready : preflight request request request calls = true := by decide +kernel", text)
        self.assertIn("preflight_sound request request request calls ready", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("axiom ", text)

    def test_strict_input(self):
        call = self.example["calls"][0]
        for invalid in ({"method": "approve) --"}, {"method": "swapA"}, {"target": "pool"},
                        {"target": "other"}, {"sender": -1}, {"sender": 2**160}, {"sender": True},
                        {"gas": 3.5}, {"static": 1}, {"args": [256]}, {"args": [2**160, 1]},
                        {"args": [256, 2**256]}, {"args": [256, False]}, {"args": [256, -1]},
                        {"amount": 4}, {"expect": True}, {"expect": "0x1"}, {"children": ["C"]}):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                trace.encode(call | invalid)
        trace.encode(call | {"args": [2**160 - 1, 2**256 - 1]})
        with self.assertRaises(ValueError):
            json.loads('{"gas":1,"gas":2}', object_pairs_hook=trace.unique)

    def test_payload(self):
        _, payload = trace.encode(self.example["calls"][9])
        self.assertEqual(payload, bytes.fromhex("95fbc11e") + (30).to_bytes(32, "big") + (1).to_bytes(32, "big"))

    def test_receipts(self):
        call = self.example["calls"][9]
        row = {"sender": 302, "target": 256, "gas": 300000, "static": False,
               "input": list(trace.encode(call)[1]), "exit": "returned",
               "data": [0] * 31 + [58],
               "children": [{"target": t, "input": [], "data": []} for t in (30, 40)]}
        self.assertEqual(trace.check([call], [copy.deepcopy(row)])[0]["data"], "0x" + "00"*31 + "3a")
        for invalid in ({"sender": 301}, {"gas": 300001}, {"target": 30}, {"input": []}, {"static": True},
                        {"exit": "reverted"}, {"data": [58]}, {"data": [0]*31 + [59]},
                        {"children": []}, {"children": list(reversed(row["children"]))}):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                trace.check([call], [copy.deepcopy(row | invalid)])
        with self.assertRaises(ValueError):
            trace.check([call], [])

    def test_claims_are_independent_of_observations(self):
        call = self.example["calls"][9]
        child = {"sender": 256, "input": "0x1234", "gas": 300, "static": False,
                 "exit": "returned", "data": "0x", "gasLeft": 50}
        row = {"exit": "returned", "data": "0x" + "00"*31 + "3a", "gasLeft": 600,
               "logs": 3, "children": [child | {"target": t} for t in (30, 40)]}

        def generate(request):
            return trace.receipts_source({"calls": [request]}, [row]).split("def requested")

        obs, claims = generate(call)
        self.assertIn("⟨.returned (EVM.write 32 58), 600, 3,", obs)
        self.assertIn("(⟨30, 30, 256, 0, [18, 52], 300, false⟩, .returned [], 50)", obs)
        self.assertIn("(some (.returned (EVM.write 32 58)), some [30, 40])", claims)
        self.assertIn("rs.map row = reported", claims)
        self.assertIn("answers (rs.map row) = expects (rs.map row)", claims)
        for illegal in ("native_decide", "axiom ", "sorry", "@ROWS@", "@STEP@"):
            self.assertNotIn(illegal, obs + claims)
        for changes in ({"expect": 59}, {"expect": "revert"}, {"children": ["B", "A"]}):
            actual, changed = generate(call | changes)
            self.assertEqual(actual, obs)
            self.assertNotEqual(changed, claims)
        self.assertIn("(none, none)", generate({})[1])
        self.assertIn("(none, some [])", generate({"children": []})[1])

    def test_reverts_and_exceptions_differ(self):
        self.assertEqual(trace.expected("empty"), ("returned", b""))
        self.assertEqual(trace.expected("revert"), ("reverted", b""))
        self.assertEqual(trace.expected("exception"), ("exception", b""))
        self.assertEqual(trace.expected("0x001A"), ("returned", b"\x00\x1a"))


if __name__ == "__main__":
    unittest.main()
