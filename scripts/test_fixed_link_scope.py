"""Check explicit allowance keys against pair method indices in the source DSL."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import fixed_pair_scope as scope
import lake_build

BASE = lake_build.ROOT / "examples/fixed"
A, B, ZERO = "0x" + "ff"*20, "0x" + "00"*19 + "01", "0x" + "00"*20
KEYS = {"allowances": [[A, B], [B, A], [ZERO, ZERO]]}
MODULES = ("DSL.Fixed.Balances", "DSL.Fixed.Declarations", "IR.Auto.Batch.PairVisitScope",
           "IR.Auto.Batch.PairLayout", "IR.Auto.Batch.PairMoves")


def load(doc):
    with TemporaryDirectory() as folder:
        p = Path(folder) / "scope.json"
        p.write_text(json.dumps(doc) if not isinstance(doc, str) else doc)
        return scope.read_link(p)


class Documents(unittest.TestCase):
    def test_legacy(self):
        for name in ("SharePool", "Token", "LiquidityInterleave"):
            path = BASE / f"{name}.scope.json"
            rows = scope.read_link(path)
            self.assertEqual(rows, scope.read(path))
            self.assertEqual(scope.link_keys(rows, "peerInputs", 1, "Token", "Provider1", "native_decide"),
                             ([], [], ""))

    def test_same_calls_different_obligations(self):
        explicit = load(KEYS)
        raw = load([{"from": ZERO, "data": "0x" + data.hex()} for _, _, data in explicit])
        self.assertEqual(explicit, raw)
        self.assertNotEqual(explicit.allowances, getattr(raw, "allowances", None))
        for image in (0, 1, 2):
            label = "peerInputs" if image else "clientInputs"
            version = f"Provider{image}" if image else "Client"
            args = (label, image, version + "DSL.Token", version, "native_decide")
            self.assertEqual(scope.link_keys(raw, *args), ([], [], ""))
            (claim,), (term,), proof = scope.link_keys(explicit, *args)
            self.assertIn(f"Batch.PairScope.collect _root_.{version}DSL.Token.methods rd{image} wr{image}", claim)
            self.assertIn(f"{label}.map Batch.PairScope.probe", claim)
            self.assertIn(f"theorem {term} :", proof)
            self.assertIn(f"{version}.pairReadIds {version}.pairWriteIds", proof)

    def test_bad_inputs(self):
        cases = [None, {}, [], [{"from": A, "data": "0x0"}], dict(KEYS, extra=1),
                 '{"allowances":[],"allowances":[]}', {"allowances": []}]
        cases += [{"allowances": rows} for rows in (
            None, "ab", {}, [None], [A], [[A]], [[A, B, A]], [[A, 1]], [[True, A]],
            [["0x01", B]], [[A, "0x"+"gg"*20]], [[A, B], ["0x"+"FF"*20, B]])]
        for doc in cases:
            with self.subTest(doc=doc), self.assertRaises(ValueError):
                load(doc)

    def test_exact(self):
        rows = load(KEYS)
        self.assertEqual(rows.allowances, ((2**160-1, 1), (1, 2**160-1), (0, 0)))
        self.assertEqual(rows[0], (0, 0, bytes.fromhex("dd62ed3e" + "00"*12 + "ff"*20 + "00"*31 + "01")))


def program(rows, *, rename=False):
    source = (BASE / "Token.lean").read_text()
    if rename:
        source = source.replace("view allowance(", "view quota(")
    imports = "".join(f"import FormalEVM.{m}\n" for m in MODULES)
    proof = imports + source + """
namespace FormalEVM
open IR.Auto IR.Auto.Batch IR.Auto.FrameProof DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
namespace Provider1
def pairReadIds := infer_pair_reads _root_.Token.methods using _root_.Token.State.limits
def events : List Event := declared_events Token
def pairWriteIds := infer_pair_moves _root_.Token.methods using _root_.Token.State.balances
  with_pairs _root_.Token.State.limits with_events events
end Provider1
"""
    (claim,), (term,), lemma = scope.link_keys(rows, "peerInputs", 1, "Token", "Provider1", "native_decide")
    return proof + f"""
namespace Request
def peerInputs : List PairScope.Request := [{scope.literals(rows)}]
def Delivery := ∃ rd1 wr1, Batch.PairScope.VisitScope _root_.Token.methods rd1 wr1 peerInputs ∧
  {claim}
end Request
namespace PairLink
open Request
theorem scope1 : PairScope.VisitScope _root_.Token.methods Provider1.pairReadIds Provider1.pairWriteIds peerInputs := by
  apply PairScope.visits
  native_decide
{lemma}
theorem verified : Delivery := ⟨Provider1.pairReadIds, Provider1.pairWriteIds, scope1, {term}⟩
end PairLink
end FormalEVM
"""


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lake_build.build(*(f"FormalEVM.{name}" for name in MODULES), stdout=subprocess.DEVNULL)

    def check(self, source, *, reject=False):
        proc = lake_build.run(lake_build.ROOT, "env", "lean", "--trust=0", "--stdin", input=source,
                              capture_output=True, text=True)
        log = proc.stdout + proc.stderr
        self.assertEqual(proc.returncode, int(reject), log)
        if reject:
            self.assertEqual(log.count("error:"), 1, log)
            self.assertIn("could not verify allowance(address,address) scope for Token", log)

    def test_token_and_renamed_getter(self):
        self.check(program(load(KEYS)))
        self.check(program(load(KEYS), rename=True), reject=True)

    def test_wrong_calldata(self):
        rows = load(KEYS)
        rows[0] = rows[1]
        self.check(program(rows), reject=True)


if __name__ == "__main__":
    unittest.main()
