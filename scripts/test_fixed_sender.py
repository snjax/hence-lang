"""Relocation of checked caller-indexed updates, local and after CALL."""
import os
import unittest

from allowance_fixture import ROOT, chain, create, encode, word
from backend import constructor, fixed_sends, fixed_update_image, fixed_updates, lift, lift_remote


def mint(base):
    return dict(name="mint", types=["uint256"], tag=0x23b872dd, target=0,
                args=["sender", "self", "arg0"], writes=[], senderBase=base,
                effect=dict(tests=[["add", ["slot", base], ["arg", 0]],
                                   ["add", ["slot", 1], ["arg", 0]]],
                            writes=[[1, ["temp", 1]], [base, ["temp", 0]]], logs=[]))


def move(base, tag=None):
    logs = [] if tag is None else [dict(name="Moved", tag=tag, args=[
        [True, ["caller", 0]], [True, ["arg", 0]], [False, ["arg", 1]]])]
    return dict(name="send", selector=0xd0679d34, types=["address", "uint256"],
                senderBase=base, tests=[], writes=[], logs=logs)


class Sender(unittest.TestCase):
    def test_relocate(self):
        for base in (2, 256, 2**256 - 2**160):
            with self.subTest(base=base):
                out = fixed_update_image.compile_runtime(fixed_updates.Updates([]),
                    methods={"mint": (0xa0712d68, 1, False)}, sends=[mint(base)])
                key = b"\x33" + constructor.push(base) + b"\x01"
                self.assertEqual(out.code.count(key + b"\x54"), 1)
                self.assertEqual(out.code.count(key + b"\x55"), 1)
                lift_remote.trace(out.code, out.body_pc[0], effects=True, mixed=True, arithmetic=True)

    def test_invalid_layout(self):
        for row in (mint(0), mint(1), mint(True), mint(2**256 - 2**160 + 1),
                    dict(mint(2), target=2), dict(mint(2), caller=2),
                    dict(mint(2), effect=None), dict(mint(3), senderBase=2),
                    dict(mint(2), before=[["le", ["slot", 3], ["lit", 0]]])):
            with self.subTest(row=row), self.assertRaises(ValueError):
                fixed_sends.Send.parse(row)

    def test_local_move(self):
        for base in (3, 256, 2**256 - 2**160):
            with self.subTest(base=base):
                rows = fixed_updates.Updates([move(base)])
                options = dict(methods={"mint": (0xa0712d68, 1, False),
                                        "send": (0xd0679d34, 2, False)},
                               sends=[mint(base)], order=["mint", "send"])
                out = fixed_update_image.compile_runtime(rows, **options)
                self.assertTrue(out.bounded)
                self.assertEqual((out.send_indices, out.action_indices), ((0,), (1,)))
                self.assertEqual(out, fixed_update_image.compile_runtime(rows, match_code=out.code, **options))
                lift_remote.trace(out.code, out.body_pc[0], effects=True, mixed=True, arithmetic=True)
                trace = lift.guarded(out.code, out.body_pc[1], arithmetic=True)
                self.assertTrue(trace.startswith("⟨[⟨4,160⟩], "))
                self.assertRegex(trace, r"\.load .*\.calc \.sub .*\.store .*\.load .*\.calc \.add .*\.store \.done")
                for key in (b"\x33", b"\x60\x04\x35"):
                    body = out.code[out.body_pc[1]:]
                    slot = key + constructor.push(base) + b"\x01"
                    self.assertIn(slot + b"\x54", body)
                    self.assertIn(slot + b"\x55", body)

    def test_move_log_sharing(self):
        row = move(4, 1234)
        other = dict(row, name="give", selector=0x11111111)
        out = fixed_update_image.compile_runtime(fixed_updates.Updates([row, other]))
        self.assertEqual(out.code.count(constructor.push(1234)), 1)
        for pc in out.body_pc:
            trace = lift.guarded(out.code, pc, arithmetic=True)
            self.assertRegex(trace, r"\.store .*\.store .*\.emit .*\.log 3")

    def test_invalid_move(self):
        row = move(3)
        for bad in (move(0), move(-1), move(True), move(2**256 - 2**160 + 1),
                    dict(row, types=["uint256", "address"]), dict(row, ack=1),
                    dict(row, before=[["lt", ["lit", 0], ["arg", 1]]]),
                    dict(row, writes=[[0, ["arg", 1]]]),
                    dict(row, tests=[["eq", ["arg", 1], ["lit", 0]]]),
                    dict(row, logs=[dict(tag=1, args=[[False, ["arg", 2]]])]),
                    dict(row, logs=[dict(tag=1, args=[[False, ["slot", 3]]])])):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                fixed_updates.Updates([bad])

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_move_receipts(self):
        with chain.anvil() as rpc:
            alice, bob = rpc.call("eth_accounts")[:2]
            a, b = int(alice, 16), int(bob, 16)
            maximum, last = 2**256 - 1, 2**160 - 1
            sig = rpc.keccak(b"send(address,uint256)")[:10]
            topic = rpc.keccak(b"Moved(address,address,uint256)")
            for base, tag, ack in ((3, None, False), (maximum-last, int(topic, 16), False),
                                   (4, None, True), (maximum-last, int(topic, 16), True)):
                row = dict(move(base, tag), ack=ack)
                rt = fixed_update_image.compile_runtime(fixed_updates.Updates([row])).code
                at = create(rpc, alice, rt, constructor.creation(rt, types=[], bindings=[]))
                # An intentionally overfunded pair exercises rollback after the debit.
                state = {base - 1: 99, base: 0, base+a: maximum, base+b: 1, base+last: 0}
                for k, n in state.items():
                    rpc.call("anvil_setStorageAt", at, "0x"+word(k), "0x"+word(n))

                def send(src, dst, n, ok=True):
                    tx = {"from": src, "to": at, "gas": hex(200000), "data": sig + encode([dst, n])}
                    self.assertEqual(rpc.query(tx), (ok, "0x" + (word(1) if ok and ack else "")))
                    receipt = rpc.send(tx)
                    self.assertEqual(receipt["status"], hex(int(ok)))
                    if ok:
                        state[base+int(src, 16)] -= n
                        state[base+dst] += n
                    logs = [dict(address=at, topics=[topic, "0x"+word(src), "0x"+word(dst)],
                                 data="0x"+word(n))] if ok and tag else []
                    self.assertEqual(chain.logs(receipt), logs)
                    rpc.check([("eth_getStorageAt", [at, hex(k), "latest"], "0x"+word(v))
                               for k, v in state.items()], "local move")

                send(alice, a, maximum)
                send(bob, b, 2, False)
                send(bob, a, 1, False)
                send(alice, b | 2**160, 1, False)
                send(alice, b, 0)
                send(alice, b, 5)
                send(bob, last, 2)
                send(bob, 0, 4)
                send(bob, a, 1, False)


if __name__ == "__main__":
    unittest.main()
