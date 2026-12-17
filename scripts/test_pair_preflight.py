"""Run the pair-domain preflight against receipt journals and negative controls."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import pair_preflight as preflight


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/fixed"
POOL = EXAMPLES / "PoolReplay.json"
MARKET = EXAMPLES / "MarketReplay.json"


def visits(domain):
    return [a for cell in domain["cells"] for a in cell["attempts"]]


class TestPairPreflight(unittest.TestCase):
    def test_market(self):
        result = preflight.check(preflight.fixed_project.read(MARKET))
        self.assertTrue(result["ok"])
        primary, holdout = result["histories"]
        self.assertEqual([primary["transactions"], holdout["transactions"]], [63, 117])
        self.assertNotEqual(primary["sha256"], holdout["sha256"])
        outcomes = Counter()
        for h, rejected in ((primary, 23), (holdout, 90)):
            roles = h["roles"]
            self.assertEqual({role: len(data["cells"]) for role, data in roles.items()},
                             {"coinX": 3, "coinY": 2, "shares": 4})
            self.assertEqual(len({d["address"] for d in roles.values()}), 3)
            self.assertEqual(len({d["versions"][0]["sha256"] for d in roles.values()}), 1)
            self.assertIn(dict(tx=rejected, child=3, status="discarded", version=0), visits(roles["coinX"]))
            outcomes.update(a["status"] for d in roles.values() for a in visits(d))
        self.assertEqual(outcomes, dict(kept=78, discarded=10, failed=4))

    def test_proxy(self):
        with TemporaryDirectory() as tmp:
            proof = Path(tmp) / "Keys.lean"
            result = preflight.check(preflight.fixed_project.read(POOL), proof=proof,
                                     proxies={"pool": EXAMPLES / "v2/SharePool.lean"})
            self.assertTrue(result["ok"])
            self.assertEqual(result["proofSha256"], sha256(proof.read_bytes()).hexdigest())
            for term in ("PairScope.shared", "PairScope.Both", "PairProxy.Reserved", "LP.Separate"):
                self.assertIn(term, proof.read_text())
        history, = result["histories"]
        self.assertEqual(history["transactions"], 66)
        roles = history["roles"]
        self.assertEqual({n: (d["frames"], len(d["cells"])) for n, d in roles.items()},
                         {"coinX": (37, 2), "coinY": (36, 2), "pool": (57, 2)})
        client = roles["pool"]
        self.assertEqual(client["clearABI"], [True, True])
        self.assertEqual(client["reserved"], ["0x" + 64 * "f"])
        self.assertEqual(Counter(a["version"] for a in visits(client)), {0: 17, 1: 17})
        self.assertEqual([c["slot"] for c in roles["coinX"]["cells"]],
                         [c["slot"] for c in roles["coinY"]["cells"]])

    def test_extra_slot_and_changed_abi(self):
        # Keep the same observed calldata but interleave another provider's methods.
        # A new selector is recognized only under the new ABI, even on discard.
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            v2 = folder / "Token.lean"
            v2.write_text((EXAMPLES / "Token.lean").read_text().replace(
                "  view totalSupply()", "  view upgrade() : uint256 => s.supply\n  view totalSupply()"))
            v1 = folder / "Old.lean"
            v1.write_text((EXAMPLES / "Token.lean").read_text().replace(
                "contract Token ", "contract Old ").replace("view allowance(", "view budget("))
            spec = json.loads(POOL.read_text())
            trace = (EXAMPLES / spec["history"]["file"]).read_text().splitlines()
            first = [json.loads(t) for t in trace[:13]]
            probe = next(t for t in first if t.get("role") == "coinX" and t["type"] == "CALL")
            # A duplicate, a value-bearing call, dirty address words and a short call.
            for data, value in (("0xdd62ed3e" + f"{1:064x}{2:064x}", 0),
                                ("0xdd62ed3e" + f"{1:064x}{2:064x}", 0),
                                ("0xdd62ed3e" + f"{2:064x}{1:064x}", 1),
                                ("0x095ea7b3" + f"{2**160:064x}{1:064x}", 0),
                                ("0xdd62ed3e", 0)):
                first.append(dict(probe, index=len(first)+1, input=data, value=value, keep=False))
            (folder / "calls.jsonl").write_text("".join(json.dumps(t) + "\n" for t in first))
            spec["client"] = str(EXAMPLES / spec["client"])
            spec["rules"] = str(EXAMPLES / spec["rules"])
            spec["providers"] = dict(coinX=v1.name, coinY=str(ROOT / "tests/FixedCredits.lean"))
            spec["history"] = dict(clientRole="pool", file="calls.jsonl")
            manifest = folder / "Project.json"
            manifest.write_text(json.dumps(spec))
            proof = folder / "Bad.lean"
            # This genuine storage word is used in both twins. Reserve it in X only.
            slot = "0x2f032a8f04207a03dd62637b7c8781250ccec862e7283865cc83bed7825e7a8b"
            result = preflight.check(preflight.fixed_project.read(manifest), proof=proof,
                                     proxies={"coinX": v2}, reserve=[("coinX", int(slot, 16))])
            self.assertFalse(result["ok"])
            self.assertFalse(proof.exists())
            roles = result["histories"][0]["roles"]
            x, y = roles["coinX"], roles["coinY"]
            self.assertEqual(y["failures"], [])
            self.assertIn(slot, [c["slot"] for c in y["cells"]])
            blocked, selector = x["failures"]
            self.assertEqual(blocked["kind"], "reserved")
            self.assertEqual(blocked["cell"]["slot"], slot)
            self.assertEqual(blocked["cell"]["attempts"][0]["tx"], 5)
            self.assertEqual(selector, dict(kind="proxy-selector", selector="0xd55ec697", version=1))
            self.assertEqual(len(x["cells"]), 3)
            self.assertEqual(x["cells"][-1]["attempts"], [
                dict(tx=i, child=0, version=1, status="discarded") for i in (14, 15)])

    def test_collision_witness(self):
        # Only this synthetic probe substitutes a constant digest. Neither the
        # CLI nor the proof generator takes a user-selected digest.
        preflight.views.fixed._lake("build", "FormalEVM.IR.Auto.Batch.PairProxy")
        probe = preflight.DRIVER.replace("LP.limit k.1 k.2", "0")
        lean = "import FormalEVM.IR.Auto.Batch.PairProxy\n" + preflight.HEADER + probe + """
#eval IO.println (showDomain [(1,2),(1,2),(2,1)] [] [[[(1,2)],[(1,2)],[(2,1)]]] []).compress
end FormalEVM.PairPreflight
"""
        out = preflight.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=lean)
        result = json.loads(out.splitlines()[-1])
        frames = [(None, dict(tx=i)) for i in range(3)]
        report = preflight.explain(result, frames, [{}])
        self.assertFalse(report["separate"])
        collision, = report["failures"]
        self.assertEqual(collision["kind"], "collision")
        self.assertEqual(collision["slot"], "0x" + "0"*64)
        self.assertEqual([a["tx"] for a in collision["left"]["attempts"]], [0, 1])
        self.assertEqual([a["tx"] for a in collision["right"]["attempts"]], [2])


if __name__ == "__main__":
    unittest.main()
