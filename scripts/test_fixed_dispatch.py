"""Short Fixed dispatch, relocation at PC 256 and unchanged indexed tables."""
from hashlib import sha256
import os
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import fixed_views
from backend import constructor, fixed, fixed_updates, generate
from backend.fixed_update_image import compile_runtime

TAGS = (0x01020304, 0x005b0001, 0x1122335b, 0x01020102)


def getters(tags):
    rows = fixed.Getters.parse([[f"g{i}", i, "uint256", None] for i in range(len(tags))])
    methods = {f"g{i}": (tag, 0, True) for i, tag in enumerate(tags)}
    return compile_runtime(fixed_updates.Updates([]), getters=rows, methods=methods,
                           order=reversed(methods))


def boundary(last_slot):
    # A PUSH2 for the final slot instead of PUSH1 moves the next entry
    # from PC 255 to PC 256 before widening both branches.
    writes = [[i, ["arg", 0]] for i in (*range(1, 33), last_slot)]
    fill = dict(name="fill", selector=TAGS[1], types=["uint256"], tests=[], writes=writes, logs=[])
    save = fill | dict(name="save", selector=TAGS[2], writes=[[0, ["arg", 0]]])
    return compile_runtime(fixed_updates.Updates([fill, save]), order=["save", "fill"])


class Dispatch(unittest.TestCase):
    def check_linear(self, out, tags, width, miss):
        self.assertEqual((out.mode, out.encoding), ("high", f"linear{8 * width}"))
        self.assertEqual([tag for tag, *_ in out.arms], list(tags))
        prefix = f"5f5c60{miss:02x}575f3560e01c"
        for tag, pc, body, _ in out.arms:
            self.assertIn(pc, generate.jumpdests(out.code))
            self.assertEqual(out.code[body-3:body], bytes([0x60, miss, 0x57]))
            prefix += f"8063{tag:08x}14{0x5f + width:02x}{pc:0{2*width}x}57"
        self.assertEqual(out.code[:miss+4], bytes.fromhex(prefix + "5b5f5ffd"))
        plan = dict(width=257, types=[], bindings=[])
        _, cert = fixed_views.certificate("Example", plan, out, "native")
        table = out.certificate(methods="methods", storage="store", events="events")
        for text in (cert, table):
            self.assertIn(f"mode := .high, encoding := .{out.encoding}, methods := [", text)

    def test_linear8(self):
        for count, miss in [(1, 20), (2, 30), (3, 40)]:
            tags = TAGS[:count]
            self.check_linear(getters(tags), tags[::-1], 1, miss)

    def test_relocation(self):
        narrow, wide = boundary(255), boundary(256)
        self.assertEqual(narrow.arms[0][1], 255)
        self.assertEqual(wide.arms[0][1], 258)
        self.check_linear(narrow, [TAGS[2], TAGS[1]], 1, 30)
        self.check_linear(wide, [TAGS[2], TAGS[1]], 2, 32)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for kernel checks")
    def test_router_bytes(self):
        source = ["import FormalEVM.IR.GatedBucket", "open FormalEVM IR",
                  "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000"]
        for slot in (255, 256):
            out = boundary(slot)
            rows = ", ".join(f"⟨{tag}, {pc}⟩" for tag, pc, *_ in out.arms)
            source.extend([
                f"def p{slot} : Bucket.Plan := {{ mode := .high, encoding := .{out.encoding}, "
                f"methods := [{rows}], fallback := none }}",
                f"def c{slot} : EVM.Bytes := {list(out.code)}",
                f"example : GatedBucket.check c{slot} p{slot} = true := by decide +kernel",
            ])
            # Lock target, shift count, tag, jump width, jump target.
            for pc in (3, 8, 14, 17, 18):
                source.append(f"example : GatedBucket.check (c{slot}.set {pc} {out.code[pc] ^ 1}) "
                              f"p{slot} = false := by decide +kernel")
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "CheckSelector.lean"
            path.write_text("\n".join(source) + "\n")
            subprocess.run(["lake", "env", "lean", "--trust=0", path], cwd=ROOT, check=True)

    def test_indexed(self):
        out = getters(TAGS)
        self.assertEqual((out.encoding, out.code[3]), ("indexed", 56))
        self.assertEqual(out.routing, "mode := .low")
        self.assertEqual(out.code.count(bytes.fromhex("5f52595ff3")), 1)  # shared MSIZE return
        self.assertEqual(sha256(out.code).hexdigest(),
                         "0640123b4fb0be492d5bac9a44fb79e0218ce7a190b3e35001fd7ca133e97cd9")

    def test_bad_selectors(self):
        for tags in ((), (1, 1), (1, 0x01020300), (0,), (-1,), (True,), (2**32+1,)):
            with self.subTest(tags=tags), self.assertRaises(ValueError):
                getters(tags)

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for CREATE")
    def test_anvil(self):
        sys.path.insert(0, str(ROOT / "experiment/erc20"))
        import chain
        with chain.anvil() as rpc:
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            for slot in (255, 256):
                out = boundary(slot)
                deployed = rpc.send(dict(base, data="0x" + constructor.creation(out.code, [], []).hex()))
                self.assertEqual(deployed["status"], "0x1")
                addr = deployed["contractAddress"]
                for tag, key in ((TAGS[1], slot), (TAGS[2], 0)):
                    call = dict(base, to=addr, data=f"0x{tag:08x}{key+1:064x}")
                    self.assertEqual(rpc.send(call)["status"], "0x1")
                    self.assertEqual(int(rpc.call("eth_getStorageAt", addr, hex(key), "latest"), 16), key+1)
                    for invalid in ("0x", f"0x{tag >> 8:06x}", "0xdeadbeef", call["data"][:-2]):
                        self.assertEqual(rpc.query(dict(call, data=invalid)), (False, "0x"))
                    self.assertEqual(rpc.query(dict(call, value="0x1")), (False, "0x"))


if __name__ == "__main__":
    unittest.main()
