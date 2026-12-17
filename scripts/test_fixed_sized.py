"""Fold the four-byte minimum into nonempty ABI headers. Keep it on nullaries."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from auto_tune import sandbox
import fixed_project as project
import fixed_views as views
from backend import bucket, constructor, fixed, fixed_dispatch, fixed_updates
from backend.fixed_update_image import compile_runtime

# Both number292() and submit25(uint256) have a zero final selector byte.
PROGRAM = """import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise
contract Feed (s, _msg) {
  state latest, prior : Nat
  view number292() : uint256 => s.latest
  external submit25(n : uint256) => update s { latest = n }
  view last() : uint256 => s.prior
  external write(n : uint256) => update s { prior = n }
}
"""


def sample(*, tags=(0, 0x11000000, 0x18000000, 0x22000100, 0x37012345, 0x40000001), **options):
    # The nullary selector 0 can also be hit by empty calldata. All but one
    # selector have zero suffix or a collision with a low-byte bucket.
    rows = fixed.Getters.parse([[f"g{i}", i, "uint256", 1 if i == 1 else None] for i in range(len(tags))])
    methods = {f"g{i}": (t, int(i == 1), True) for i, t in enumerate(tags)}
    return compile_runtime(fixed_updates.Updates([]), getters=rows, methods=methods, **options)


class Sized(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_final_layout(self):
        # With these weights one continuation shrinks from 1385 to 1381
        # after ABI relocation. Its 1382-byte competitor stays at 1382.
        path = views.fixed.ROOT / "examples/fixed/SharePool.lean"
        weights = dict(addLiquidity=7, allowance=3, approve=5, balanceOf=2, quoteX=2, quoteY=1,
                       removeLiquidity=13, seed=6, sellX=2, sellY=2, totalShares=2,
                       transfer=3, transferFrom=9)
        files = views.generate_package("build", path, None, "native", path.read_text(), optimize=True,
                                       expected_calls=100, call_weights=weights, allow_constructor_suffix=True)
        code = bytes.fromhex(files["runtime.hex"].strip().removeprefix("0x"))
        self.assertLessEqual(len(code), 1381)

    def test_profiles(self):
        for guided in (True, False):
            expected = project.automatic_profiles(guided, stack=True)
            expected["client"]["sized_entry"] = True
            self.assertEqual(project.automatic_profiles(guided, sized=True), expected)
        self.assertEqual(project.profiles({"client": {"sizedEntry": True}}), {"client": {"sized_entry": True}})
        with self.assertRaisesRegex(ValueError, "unsupported providers"):
            project.profiles({"providers": {"sizedEntry": True}})

    def test_recovery(self):
        old = sample()
        new = sample(sized_entry=True)
        self.assertEqual((old.encoding, new.encoding), ("absolute", "sizedAbsolute"))
        self.assertEqual(len(old.code) - len(new.code), 8)
        self.assertLess(fixed_dispatch.deployment(new.code, None), fixed_dispatch.deployment(old.code, None))
        self.assertEqual(sample(match_code=new.code), new)
        self.assertEqual(sample(match_code=old.code), old)
        self.assertEqual(fixed_dispatch.header_prices(new.arms, new.encoding)[0], 40)
        self.assertEqual(fixed_dispatch.header_prices(new.arms, new.encoding)[0x11000000], 29)
        pc = new.arms[1][1]
        for at in (pc + 2, pc + 4, pc + 5, pc + 6, pc + 7):
            mutated = new.code[:at] + bytes([new.code[at] ^ 1]) + new.code[at+1:]
            with self.assertRaisesRegex(ValueError, "differs"):
                sample(match_code=mutated)
        for options in (dict(sized_entry=1), dict(sized_entry=True, match_code=old.code)):
            with self.assertRaises(ValueError):
                sample(**options)
        # No perfect high/low layout. Also keep linear and nonzero-suffix entries unchanged.
        for tags in ((1, 0x100, 0x200, 3), (1, 0x100), (1, 2, 3, 4)):
            self.assertEqual(sample(tags=tags), sample(tags=tags, sized_entry=True))

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_checked_guards(self):
        out = sample(sized_entry=True)
        rows = ", ".join(f"⟨{t}, {pc}⟩" for t, pc, *_ in out.arms)
        _, nullary, *_ = out.arms[0]
        tag, pc, *_ = out.arms[1]
        # Rewrite the table to skip the nullary guard and also claim a
        # merged landing in the untrusted plan. Both must be checked.
        branch = bucket.branch(0, nullary - 8)
        pos = out.code.index(branch)
        forged = out.code[:pos] + bucket.branch(0, nullary) + out.code[pos + len(branch):]
        source = [
            "import FormalEVM.IR.FixedEntry", "open FormalEVM IR",
            f"def p : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
            f"def c : EVM.Bytes := {list(out.code)}",
            "#guard GatedBucket.check c p true",
            "#guard !(GatedBucket.check c p false)",
            f"#guard FixedEntry.gate true c p ⟨{tag}, {pc}⟩ 36",
            f"#guard !(FixedEntry.gate true c p ⟨{tag}, {pc}⟩ 4)",
            f"#guard !(GatedBucket.check {list(forged)} {{p with encoding := .sizedAbsolute [0,{tag}]}} true)",
        ]
        for at in (pc + 2, pc + 4, pc + 5, pc + 6, pc + 7):
            source.append(f"#guard !(FixedEntry.gate true (c.set {at} {out.code[at]^1}) p ⟨{tag}, {pc}⟩ 36)")
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source="\n".join(source))

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_feed(self):
        with TemporaryDirectory() as root:
            path = Path(root) / "Feed.lean"
            path.write_text(PROGRAM)
            files = views.generate_package("build", path, None, "native", PROGRAM,
                                           sized_entry=True, minimax_dispatch=True, price_headers=True)
            self.assertIn(".sizedAbsolute [2919633152]", files["Certificate.lean"])
            for name in files:
                (Path(root) / name).write_text(files[name])
            rebuilt = views.generate_package("verify", path, Path(root), "native", PROGRAM)
            self.assertEqual(rebuilt, files)
            views.replay(rebuilt, "native")

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_refusal(self):
        with sandbox() as (rpc, _, _):
            base = dict(gas=hex(2_000_000)) | {"from": rpc.call("eth_accounts")[0]}
            gas = []
            for out in (sample(), sample(sized_entry=True)):
                creation = "0x" + constructor.creation(out.code, [], []).hex()
                addr = rpc.send(dict(base, data=creation))["contractAddress"]
                # A short input that is zero-padded to the nonempty selector
                # now runs the full size/value check. Measure this separately.
                gas.append([int(rpc.send(dict(base, to=addr, data="0x11" + "00" * n))["gasUsed"], 16)
                            for n in (0, 35)])
                for tag, _, _, width in out.arms:
                    payload = tag.to_bytes(4, "big") + bytes(width - 4)
                    for n in range(width):
                        self.assertEqual(rpc.query(dict(base, to=addr, data="0x" + payload[:n].hex())), (False, "0x"))
                    for suffix in ("", "ff"):
                        tx = dict(base, to=addr, data="0x" + payload.hex() + suffix)
                        self.assertEqual(rpc.query(tx), (True, "0x" + "00"*32))
                        self.assertEqual(rpc.query(dict(tx, value="0x1")), (False, "0x"))
            self.assertEqual([b - a for a, b in zip(*gas)], [7, -22])


if __name__ == "__main__":
    unittest.main()
