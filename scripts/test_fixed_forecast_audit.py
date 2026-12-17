"""Check the export boundary with a minimal Fixed gas transcript, without Lean builds."""
import json
import sys
import unittest

from test_fixed_predictions import BALANCE, ROOT, collection, encoded

sys.path.insert(0, str(ROOT))
import fixed_gas


BASE = "FormalEVM.FixedRequest.entries._native.native_decide.ax_1_4"
NATIVE = "FormalEVM.FixedGas.verifiedForecast._native.native_decide.ax_1_2"
CLAIM = "decide (FormalEVM.FixedGas.forecastRows.isSome = true) = true"


class ForecastAudit(unittest.TestCase):
    def setUp(self):
        batch = collection()
        batch["requests"] = batch["requests"][:1]
        self.raw = encoded(batch)
        self.files = {
            "runtime.hex": "00", "Certificate.lean": "theorem readSemantics :",
            "abi.json": json.dumps([dict(type="function", name="balance", inputs=[])]),
            "assumptions.json": json.dumps(dict(staticcalls=[
                dict(name="balance", method="balanceOf", args=["self"])])),
        }
        self.trust = dict(policy="native", additional=[
            dict(name=BASE, claim="decide (accepted = true) = true", provider="native_decide")])
        self.facts = {"propext": "standard", BASE: self.trust["additional"][0]["claim"], NATIVE: CLAIM}
        self.roots = {name: ["propext"] for name in
                      ("dispatch_eq", "checked", "actions", "tokenEffects", "tokenReads", "tokenMoves")}
        self.roots["tokenReads"].append(BASE)
        self.roots["verifiedForecast"] = list(self.facts)
        row = dict(signature="balance()", requests=[BALANCE], frame=7236)
        self.call = dict(row, returns=[7], cells=[dict(token=200, slot=17)])
        code = (ROOT / "backend/token.runtime.hex").read_text().strip().removeprefix("0x")
        self.data = dict(methods=[dict(signature="balance()", selector=0xb69ef8a8, view=True,
                                       entryFee=188, minCalldataBytes=4)],
                         checked=dict(indices=[], bounds=[]), actions=dict(indices=[], bounds=[]),
                         tokenReads=dict(indices=[0], bounds=[dict(row, body=7048)]),
                         tokenMoves=dict(indices=[], bounds=[]), tokenRuntime=list(bytes.fromhex(code)),
                         deployment=111665, forecasts=[self.call])

    def output(self):
        lines = ["FIXED_GAS " + json.dumps(self.data)]
        lines.extend(f"'FormalEVM.FixedGas.{name}' depends on axioms: [{', '.join(facts)}]"
                     for name, facts in self.roots.items())
        lines.extend("FEM_AXIOM " + json.dumps(dict(name=name, claim=claim))
                     for name, claim in self.facts.items())
        return "\n".join(lines)

    def parse(self, text=None):
        return fixed_gas.parse(text or self.output(), self.files, self.trust, shared=False, requests=self.raw)

    def test_export(self):
        report = self.parse()["token"]["requests"]
        self.assertEqual(report["calls"], [self.call])
        self.assertEqual(report["trust"]["theorem"], "FormalEVM.FixedGas.verifiedForecast")

    def test_missing_axiom_reports(self):
        for root in self.roots:
            with self.subTest(root=root), self.assertRaisesRegex(ValueError, "Missing or ambiguous"):
                self.parse(self.output().replace(f"'FormalEVM.FixedGas.{root}'", "'absent'"))
        del self.facts[NATIVE]
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            self.parse()
        self.roots["verifiedForecast"].remove(NATIVE)
        with self.assertRaisesRegex(ValueError, "forecast"):
            self.parse()

    def test_forged_native(self):
        for fake in (NATIVE.replace("verifiedForecast", "unrelated"), BASE.replace("entries", "other")):
            with self.subTest(fake=fake), self.assertRaises(ValueError):
                self.parse(self.output().replace(NATIVE, fake))
        for name in (NATIVE, BASE):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "forecast"):
                self.parse(self.output().replace(self.facts[name], "decide (False) = true"))
        self.trust["policy"] = "z3"
        with self.assertRaisesRegex(ValueError, "native"):
            self.parse()

    def test_extra_forecast_decision(self):
        other = NATIVE.replace("ax_1_2", "ax_1_3")
        self.facts[other] = CLAIM
        self.roots["verifiedForecast"].append(other)
        with self.assertRaisesRegex(ValueError, "forecast decision"):
            self.parse()

    def test_method(self):
        for patch in (dict(signature="other()"), dict(frame=7235), dict(frame=7236.0), dict(requests=[])):
            with self.subTest(patch=patch), self.assertRaisesRegex(ValueError, "certified method"):
                self.data["forecasts"] = [dict(self.call, **patch)]
                self.parse()

    def test_wrong_token(self):
        self.call["cells"][0]["token"] = 201
        with self.assertRaisesRegex(ValueError, "token"):
            self.parse()
        self.call["cells"][0]["token"] = 200
        self.data["tokenRuntime"][0] ^= 1
        with self.assertRaisesRegex(ValueError, "token image"):
            self.parse()

    def test_storage_keys(self):
        for cells in (None, [dict(token=200, slot=2**256)], [dict(token=200.0, slot=17)]):
            with self.subTest(cells=cells), self.assertRaises(ValueError):
                self.call["cells"] = cells
                self.parse()


if __name__ == "__main__":
    unittest.main()
