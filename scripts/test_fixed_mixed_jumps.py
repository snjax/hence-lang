"""Opt-in compact linear dispatch, including legacy replay and direct entry."""
import os
import subprocess
import sys
import unittest

from test_fixed_dispatch import ROOT, getters, fixed_dispatch, constructor

TAGS = [*range(1, 16), 0x12340000]  # the final selector also needs a short-data gate
PROFILE = dict(expected_calls=100, call_weights={f"g{i}": 4 if i < 8 else 3 for i in range(16)})


class MixedJumps(unittest.TestCase):
    def test_relocation_and_replay(self):
        for gate in (False, True):
            with self.subTest(guarded=gate):
                old = getters(TAGS, guarded=gate, **PROFILE)
                new = getters(TAGS, guarded=gate, mixed_jumps=True, **PROFILE)
                self.assertEqual((old.encoding, new.encoding), ("linear16", "linearMixed"))
                self.assertEqual(old.dispatch_tags, new.dispatch_tags)
                self.assertEqual(len(old.code) - len(new.code), 7)
                self.assertLess(fixed_dispatch.deployment(new.code, None), fixed_dispatch.deployment(old.code, None))
                for tag in [*TAGS, 0]:
                    weights = dict.fromkeys(TAGS, 0) | {tag: 1}
                    def price(out):
                        return fixed_dispatch.routing(out.dispatch_tags, out.mode, out.encoding, weights)
                    self.assertEqual(price(old), price(new))
                for out in (old, new):
                    self.assertEqual(getters(TAGS, guarded=gate, match_code=out.code), out)
                widths = fixed_dispatch.linear_widths(new.code, 16, guarded=gate)
                self.assertEqual(widths, (2,) + 7*(1,) + 8*(2,))
                start = pc = 10 if gate else 5
                for width, (tag, target, *_) in zip(widths, new.route_arms, strict=True):
                    landing = target - (8 if tag % 256 == 0 else 0)
                    self.assertEqual(width, 1 if landing < 256 else 2)
                    self.assertEqual(int.from_bytes(new.code[pc+8:pc+8+width], "big"), landing)
                    pc += 9 + width
                self.assertEqual(new.code[pc:pc+4], bytes.fromhex("5b5f5ffd"))
                for offset in (7, 9, 18, 19):  # wide and narrow PUSH, destination
                    bad = bytearray(new.code)
                    bad[start + offset] ^= 1
                    with self.assertRaisesRegex(ValueError, "differs"):
                        getters(TAGS, guarded=gate, match_code=bytes(bad))

    def test_unaffected_layouts(self):
        for n in (2, 23):
            tags = list(range(1, n+1))
            self.assertEqual(getters(tags, expected_calls=100),
                             getters(tags, expected_calls=100, mixed_jumps=True))
        with self.assertRaisesRegex(ValueError, "boolean"):
            getters(TAGS, mixed_jumps=1)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for Cancun receipts")
    def test_anvil_landing_and_gas(self):
        sys.path.insert(0, str(ROOT / "experiment/erc20"))
        import chain
        with chain.anvil() as rpc:
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            plan = dict(types=[], bindings=[(slot, "lit", slot+17) for slot in range(len(TAGS))])
            calls = [f"{tag:08x}" for tag in TAGS] + ["", "12", "1234", "123400", "ffffffff"]
            for gate in (False, True):
                fees = {}
                for mixed in (False, True):
                    image = getters(TAGS, **PROFILE, guarded=gate, mixed_jumps=mixed, creation_plan=plan)
                    init = constructor.creation(image.code, **plan)
                    receipt = rpc.send(dict(base, data="0x"+init.hex()))
                    self.assertEqual(receipt["status"], "0x1")
                    target = receipt["contractAddress"]
                    variable = fixed_dispatch.deployment(image.code, plan)
                    prices = {"deploy": int(receipt["gasUsed"], 16) - variable}
                    for i, raw in enumerate(calls):
                        tx = dict(base, to=target, data="0x" + raw)
                        hit = i < len(TAGS)
                        self.assertEqual(rpc.query(tx), (hit, f"0x{i+17:064x}" if hit else "0x"))
                        receipt = rpc.send(tx)
                        self.assertEqual(receipt["status"], "0x1" if hit else "0x0")
                        prices[raw] = int(receipt["gasUsed"], 16)
                    fees[mixed] = prices
                self.assertEqual(fees[False], fees[True])

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for kernel checks")
    def test_lean_accepts_both_encodings_and_rejects_edits(self):
        source = ["import FormalEVM.IR.GatedBucket", "open FormalEVM IR",
                  "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000"]
        for gate in (False, True):
            for mixed in (False, True):
                out = getters(TAGS, guarded=gate, mixed_jumps=mixed, **PROFILE)
                key = f"{int(gate)}{int(mixed)}"
                rows = ", ".join(f"⟨{tag},{pc}⟩" for tag, pc, *_ in out.route_arms)
                args = f"p{key} true {str(gate).lower()}"
                source.extend([
                    f"def p{key} : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
                    f"def c{key} : EVM.Bytes := {list(out.code)}",
                    f"example : GatedBucket.check c{key} {args} = true := by decide +kernel",
                ])
                if mixed:
                    for pc in (7, 9, 18, 19):
                        pc += 10 if gate else 5
                        source.append(f"example : GatedBucket.check (c{key}.set {pc} {out.code[pc] ^ 1}) "
                                      f"{args} = false := by decide +kernel")
        subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], check=True, cwd=ROOT,
                       input="\n".join(source), text=True)


if __name__ == "__main__":
    unittest.main()
