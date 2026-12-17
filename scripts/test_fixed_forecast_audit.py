"""Check the export boundary with a minimal Fixed gas transcript, without Lean builds."""
import hashlib
import json
import sys
import unittest

from test_fixed_predictions import (BALANCE, CLIENT, PULL, ROOT, SEND, TRADER, X, Y,
                                    collection, encoded, share_pool)

sys.path.insert(0, str(ROOT))
from fixed_forecast_receipts import validate
import fixed_gas


BASE = "FormalEVM.FixedRequest.entries._native.native_decide.ax_1_4"
NATIVE = "FormalEVM.FixedGas.verifiedForecast._native.native_decide.ax_1_2"
CLAIM = "decide (FormalEVM.FixedGas.forecastRows.isSome = true) = true"


def word(n):
    return list(n.to_bytes(32, "big"))


def child(selector, *args, out=1, target=X, static=False, gas=2276, used=2273):
    data = list(bytes.fromhex(selector)) + [b for arg in args for b in word(arg)]
    return dict(sender=CLIENT, target=target, data=data, output=word(out), static=static, gas=gas, used=used)


class ForecastAudit(unittest.TestCase):
    def setUp(self):
        batch = collection()
        batch["requests"] = batch["requests"][:1]
        self.request = batch["requests"][0]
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
        self.call = dict(row, returns=[7], cells=[dict(token=200, slot=17)],
                         intrinsic=21064, gross=28293, refund=0, used=28293, logs=[],
                         children=[child("70a08231", CLIENT, out=7, static=True)])
        code = (ROOT / "backend/token.runtime.hex").read_text().strip().removeprefix("0x")
        self.data = dict(methods=[dict(signature="balance()", selector=0xb69ef8a8, view=True,
                                       entryFee=188, minCalldataBytes=4)],
                         checked=dict(indices=[], bounds=[]), actions=dict(indices=[], bounds=[]),
                         tokenReads=dict(indices=[0], bounds=[dict(row, body=7048)]),
                         tokenMoves=dict(indices=[], bounds=[]), tokenRuntime=list(bytes.fromhex(code)),
                         forecastInput=hashlib.sha256(self.raw).hexdigest(), forecastSeries=False,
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

    def test_stale_forecast(self):
        saved = self.output()
        self.raw = encoded(dict(json.loads(self.raw), sequential=True))
        with self.assertRaisesRegex(ValueError, "input or mode"):
            self.parse(saved)
        self.data["forecastInput"] = hashlib.sha256(self.raw).hexdigest()
        for mode in (False, 1, None):
            self.data["forecastSeries"] = mode
            with self.assertRaisesRegex(ValueError, "input or mode"):
                self.parse()
        self.data["forecastSeries"] = True
        self.assertTrue(self.parse()["token"]["requests"]["sequential"])
        self.raw = encoded(dict(json.loads(self.raw), creator=101))
        with self.assertRaisesRegex(ValueError, "input or mode"):
            self.parse()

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

    def test_receipt(self):
        validate(self.request, self.call, CLIENT)
        for key in ("intrinsic", "gross", "refund", "used", "logs", "children", "returns"):
            with self.subTest(missing=key), self.assertRaises(ValueError):
                validate(self.request, {k: v for k, v in self.call.items() if k != key}, CLIENT)
        for patch in (dict(intrinsic=21065), dict(gross=28301, used=28301),
                      dict(used=28292), dict(gross=28293.0), dict(refund=True),
                      dict(refund=5659, used=22634), dict(gross=22000, used=22000),
                      dict(returns=[2**256]), dict(returns=[False]), dict(returns=7),
                      dict(children=[]), dict(children=self.call["children"] * 2),
                      dict(logs=None), dict(logs=[dict(address=X, topics=[], data=[])])):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                validate(self.request, dict(self.call, **patch), CLIENT)

    def test_child(self):
        frame, = self.call["children"]
        data = frame["data"]
        for patch in (dict(sender=TRADER), dict(sender=float(CLIENT)), dict(target=Y),
                      dict(target=2**160), dict(static=1), dict(static=False), dict(used=-1),
                      dict(gas=7237), dict(gas=2272), dict(used=0), dict(used=2273.0),
                      dict(output=word(7)[:-1]), dict(output=[True] + word(7)[1:]),
                      dict(output=word(7) + [0]), dict(data=data[:-1]), dict(data=data + [0]),
                      dict(data=data[:4] + word(2**160 + CLIENT)), dict(data=[256] + data[1:]),
                      dict(data=[0] + data[1:]), dict(unknown=True)):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                validate(self.request, dict(self.call, children=[dict(frame, **patch)]), CLIENT)

    def test_reads(self):
        supply = child("18160ddd", out=10**24, static=True, used=150)
        allowance = child("dd62ed3e", TRADER, CLIENT, out=100, static=True, gas=2600, used=2366)
        call = dict(self.call, requests=["totalSupply()", "allowance(address,address)"],
                    children=[supply, allowance])
        validate(self.request, call, CLIENT)
        for patch in (dict(children=[allowance, supply]), dict(cells=[]),
                      dict(children=[dict(supply, target=CLIENT), allowance]),
                      dict(requests=["totalSupply()", "approve(address,uint256)"])):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                validate(self.request, dict(call, **patch), CLIENT)

    def test_multi_token(self):
        req = share_pool()["requests"][1]
        # The two token logs follow the payment order. Client events are separate.
        tag = 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
        collect = child("23b872dd", TRADER, CLIENT, 100, gas=78841, used=15364)
        send = child("a9059cbb", TRADER, 181, target=Y, gas=62753, used=27270)
        first = dict(address=X, topics=[tag, TRADER, CLIENT], data=word(100))
        last = dict(address=Y, topics=[tag, CLIENT, TRADER], data=word(181))
        note = dict(address=CLIENT, topics=[29], data=word(3))
        call = dict(signature="sellX(uint256,uint256)", frame=94741, returns=[],
                    cells=[dict(token=t, slot=i) for i, t in enumerate([X, Y, X, X, X, X, Y, Y])],
                    requests=[BALANCE, BALANCE, PULL, BALANCE, SEND],
                    children=[child("70a08231", CLIENT, out=1000, static=True, gas=88268),
                              child("70a08231", CLIENT, out=2000, static=True, target=Y, gas=81295),
                              collect, child("70a08231", CLIENT, out=1100, static=True, gas=63519, used=273),
                              send],
                    intrinsic=21344, gross=79760, refund=9600, used=70160,
                    logs=[first, last, note])
        validate(req, call, CLIENT)
        validate(req, dict(call, refund=15952, used=63808), CLIENT)  # Exactly a fifth of gross.
        prefix = call["children"][:-1]
        for patch in (dict(children=list(reversed(call["children"]))),
                      dict(children=prefix + [dict(send, static=True)]),
                      dict(children=prefix + [dict(send, output=word(0))]),
                      dict(children=prefix + [dict(send, gas=90000)]),
                      dict(logs=[last, first, note]), dict(logs=[first, note]),
                      dict(logs=[first, dict(last, data=word(180))]),
                      dict(logs=[first, last, dict(note, topics=[0] * 5)]),
                      dict(logs=[first, last, dict(note, topics=[2**256])]),
                      dict(logs=[first, last, dict(note, data=[-1])]),
                      dict(logs=[first, last, dict(note, address=2**160)])):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                validate(req, dict(call, **patch), CLIENT)


if __name__ == "__main__":
    unittest.main()
