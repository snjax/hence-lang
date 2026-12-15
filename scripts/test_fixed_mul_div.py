"""Replay local checked MUL/DIV, including an invalid divisor source."""
from dataclasses import replace
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
from backend import fixed, fixed_updates
from backend.fixed_update_image import compile_runtime
import fixed_views

SCALE = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.CheckedMath
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Scale (s, _msg) {
  state last : Nat
  view price() : uint256 => s.last
  external ratio(x : uint256, y : uint256, z : uint256) => do
    let next ← checked (x * y / z)
    update s {last = next}
  external adjust(byHowMuch : uint256) => do
    let next ← checked (s.last / byHowMuch)
    update s {last = next}
}
"""


class CheckedUpdates(unittest.TestCase):
    def test_word_bounds(self):
        for op in ("mul", "div", "add", "sub"):
            row = dict(name="f", selector=1, types=["uint256"], logs=[],
                       tests=[[op, ["slot", 0], ["arg", 0]]], writes=[[0, ["temp", 0]]])
            out = compile_runtime(fixed_updates.Updates([row]))
            self.assertTrue(out.bounded)
            cert = out.certificate(methods="methods", storage="slots", events="events")
            self.assertIn("Eventful.Ready (Words slots)", cert)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for replay")
    def test_replay(self):
        with TemporaryDirectory() as tmp:
            src, pkg = Path(tmp) / "Scale.lean", Path(tmp) / "Package"
            src.write_text(SCALE)
            fixed._lake("build", "FormalEVM.DSL.Fixed.CheckedMath")
            for action in ("build", "verify"):
                subprocess.run([sys.executable, "scripts/fem.py", action, src, pkg,
                                "--engine", "fixed"], cwd=ROOT, check=True)
            prelude = fixed_views.prelude(src)
            _, getters, updates, methods, *_ = fixed_views.propose(prelude, "Scale")
            out = compile_runtime(updates, getters=getters, methods=methods, order=methods)
            self.assertEqual(out.code.hex(), (pkg / "runtime.hex").read_text().strip())
            if os.environ.get("FIXED_ANVIL") == "1":
                self.exercise((pkg / "creation.hex").read_text().strip(), methods)

            # Relift fresh traces from the wrong bytecode. All structural checks
            # still succeed, but x * y / y does not implement x * y / z.
            wrong = bytearray(out.code)
            offset = wrong.index(bytes.fromhex("604435"), out.body_pc[1])
            wrong[offset + 1] = 36
            for candidate, expected in [(out, True), (replace(out, code=bytes(wrong)), False)]:
                proof = prelude + candidate.certificate(
                    methods="Scale.methods", storage="FormalEVM.FixedRequest.slots",
                    events="FormalEVM.FixedRequest.events")
                r = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"],
                                   input=proof, text=True, capture_output=True, cwd=ROOT)
                self.assertEqual(r.returncode == 0, expected, r.stdout + r.stderr)
                if not expected:
                    self.assertIn("WidthGuard.Implements", r.stdout)

    def exercise(self, creation, methods):
        sys.path.insert(0, str(ROOT / "experiment/erc20"))
        import chain
        with chain.anvil() as rpc:
            tx = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            deploy = rpc.send(dict(tx, data="0x" + creation))
            self.assertEqual(deploy["status"], "0x1")
            tx["to"] = deploy["contractAddress"]

            def run(name, *args, ok=True, result):
                data = f"0x{methods[name][0]:08x}" + "".join(f"{v:064x}" for v in args)
                self.assertEqual(rpc.send(dict(tx, data=data))["status"], hex(int(ok)))
                price = dict(tx, data=f"0x{methods['price'][0]:08x}")
                self.assertEqual(rpc.query(price), (True, f"0x{result:064x}"))

            run("ratio", 7, 6, 4, result=10)
            run("adjust", 3, result=3)
            run("adjust", 0, ok=False, result=3)
            run("ratio", 2**255, 2, 2, ok=False, result=3)
            run("ratio", 0, 1, 0, ok=False, result=3)
            run("ratio", 2**256 - 1, 1, 1, result=2**256 - 1)
            run("ratio", 0, 2**256 - 1, 7, result=0)


if __name__ == "__main__":
    unittest.main()
