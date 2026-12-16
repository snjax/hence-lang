"""Check pair lookups and grants alongside local and external share movements."""
import os
import unittest

from allowance_fixture import chain, create, encode, word
from backend import constructor, fixed, fixed_update_image, fixed_updates, generate, lift, lift_remote
from test_fixed_sender import mint, move


def plans(base=3, *, unlimited=False, ack=True, events=True):
    grant = dict(name="approve", selector=0x095ea7b3, types=["address", "uint256"],
                 tests=[], writes=[[2, ["arg", 1]]], pairBase=base, ack=ack, logs=[])
    spend = dict(name="transferFrom", selector=0x23b872dd, types=["address", "address", "uint256"],
                 tests=[["subFinite" if unlimited else "sub", ["slot", 2], ["arg", 2]]],
                 writes=[[2, ["temp", 0]]], pairBase=base, ack=ack, logs=[])
    if events:
        grant["logs"] = [dict(tag=generate.APPROVAL, args=[
            [True, ["caller", 0]], [True, ["arg", 0]], [False, ["arg", 1]]])]
        spend["logs"] = [dict(tag=generate.TRANSFER, args=[
            [True, ["arg", 0]], [True, ["arg", 1]], [False, ["arg", 2]]])]
    return grant, spend


def mixed(base, **options):
    getters = fixed.PairGetters.parse([["allowance"], ["balanceOf", base, "uint256", 2**160],
                                       ["totalSupply", 1, "uint256", None]], ("allowance",))
    updates = fixed_updates.Updates([*plans(base, **options), move(base, generate.TRANSFER)])
    methods = {"approve": (0x095ea7b3, 2, False), "mint": (0xa0712d68, 1, False),
               "balanceOf": (0x70a08231, 1, True), "allowance": (0xdd62ed3e, 2, True),
               "transferFrom": (0x23b872dd, 3, False), "send": (0xd0679d34, 2, False),
               "totalSupply": (0x18160ddd, 0, True)}
    return dict(updates=updates, getters=getters, methods=methods, order=methods, sends=[mint(base)])


class Pairs(unittest.TestCase):
    def test_lift(self):
        for base in (3, 256, 2**160):
            options = mixed(base, unlimited=base == 256, ack=base != 3)
            getters = options["getters"]
            self.assertEqual(getters.scalars, {"totalSupply": 1})
            self.assertEqual([getters.arity(r) for r in getters.rows], [2, 1, 0])
            out = fixed_update_image.compile_runtime(**options, expected_calls=100)
            self.assertTrue(out.bounded)
            self.assertEqual(out, fixed_update_image.compile_runtime(**options, match_code=out.code))
            self.assertEqual((out.action_indices, out.send_indices), ((0, 4, 5), (1,)))
            code, pcs = out.code, out.body_pc
            # Only the grant writes unconditionally after its ABI checks.
            self.assertFalse(code.startswith((lift.LOCAL, lift.ACQUIRE), pcs[0] + 9))
            for entry in (pcs[4] + 18, pcs[5] + 9):
                self.assertTrue(code.startswith(lift.LOCAL, entry))
                with self.assertRaisesRegex(ValueError, "direct write"):
                    lift.trace(code, entry + len(lift.LOCAL), effects=True)
            lift_remote.trace(code, pcs[1], effects=True, mixed=True, arithmetic=True)
            self.assertIn(".hashPair", lift.read_memory(code, pcs[3] + 18))
            grant, spend, local = [lift.guarded(code, pcs[i], arithmetic=True) for i in out.action_indices]
            self.assertIn(".hashPair", grant)
            self.assertIn(".logFrom 3 2", grant)
            self.assertEqual(spend.count(".hashPair"), 1)
            self.assertEqual(spend.count(".deny "), 3)
            self.assertEqual(spend.count(".store"), 3)
            self.assertIn(".logFrom 3 2", spend)
            compact = lift.guarded(code, pcs[4], arithmetic=True, memory_arithmetic=True)
            self.assertEqual(compact.count(".calc .sub "), 2)
            self.assertEqual(compact.count(".calc .add "), 1)
            self.assertNotIn(".deny ", compact)
            self.assertEqual(compact.count(".store"), 3)
            self.assertIn(".logFrom 3 2", compact)
            self.assertLess(len(compact), len(spend))
            # Mutate an instruction in only the first SUB! block. The remaining
            # two guards still fold, while this one needs an explicit branch.
            altered = bytearray(code)
            guard = dict(lift.ARITHMETIC)["sub"]
            at = altered.index(guard, pcs[4])
            altered[at] = 0x81  # DUP2 in place of DUP1
            mixed_path = lift.guarded(altered, pcs[4], arithmetic=True, memory_arithmetic=True)
            self.assertEqual(mixed_path.count(".deny "), 1)
            self.assertEqual(mixed_path.count(".calc .sub "), 1)
            self.assertEqual(mixed_path.count(".calc .add "), 1)
            self.assertIn(".log 3", local)
            self.assertIn(lift.LOCAL, code)

    def test_invalid(self):
        grant, spend = plans()
        for row in (dict(grant, pairBase=True), dict(grant, pairBase=0), dict(spend, pairBase=2**160+1),
                    dict(grant, senderBase=3), dict(grant, before=[["eq", ["lit", 0], ["arg", 0]]]),
                    dict(spend, tests=[]), dict(spend, tests=[["sub", ["slot", 0], ["arg", 2]]]),
                    dict(grant, writes=[[0, ["arg", 1]]]), dict(spend, writes=[[2, ["arg", 2]]]),
                    dict(spend, logs=[dict(tag=1, args=[[False, ["slot", 2]]])])):
            with self.subTest(row=row), self.assertRaises(ValueError):
                fixed_updates.Updates([row])
        with self.assertRaises(ValueError):
            fixed.PairGetters((fixed.PairGetter("limit"),), ())
        with self.assertRaises(ValueError):
            fixed.PairGetters((fixed.Getter("limit", 0, "uint256", None),), ("limit",))

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_cancun(self):
        maximum = 2**256 - 1
        with chain.anvil() as rpc:
            owner, agent, other = rpc.call("eth_accounts")[:3]
            key = 2**161 | int(rpc.keccak(bytes.fromhex(encode([owner, agent]))), 16)
            for base, unlimited, ack, events in ((3, False, True, True), (256, True, False, False),
                                                  (2**160, True, True, True)):
                opts = mixed(base, unlimited=unlimited, ack=ack, events=events)
                code = fixed_update_image.compile_runtime(**opts).code
                contract = create(rpc, owner, code, constructor.creation(code, types=[], bindings=[]))
                balances = {owner: 10, agent: 0, other: maximum}
                for who, balance in balances.items():
                    rpc.call("anvil_setStorageAt", contract, "0x"+word(base+int(who, 16)), "0x"+word(balance))

                def call(origin, method, *args):
                    data = f"0x{opts['methods'][method][0]:08x}" + encode(args)
                    return {"from": origin, "to": contract, "gas": hex(300000), "data": data}

                def state(amount):
                    checks = [("eth_getStorageAt", [contract, hex(key), "latest"], "0x"+word(amount))]
                    for a, b, value in ((owner, agent, amount), (agent, owner, 0), (owner, other, 0)):
                        tx = call(other, "allowance", a, b)
                        checks.append(("eth_call", [tx, "latest"], "0x"+word(value)))
                    for who, value in balances.items():
                        tx = call(other, "balanceOf", who)
                        checks.append(("eth_call", [tx, "latest"], "0x"+word(value)))
                    rpc.check(checks, "pair state")

                def write(tx, tag, dst, n, ok):
                    self.assertEqual(rpc.query(tx), (ok, "0x" + (word(1) if ok and ack else "")))
                    receipt = rpc.send(tx)
                    self.assertEqual(receipt["status"], hex(int(ok)))
                    topics = [tag, "0x"+word(owner), "0x"+word(dst)]
                    logs = [dict(address=contract, topics=topics, data="0x"+word(n))] if ok and events else []
                    self.assertEqual(chain.logs(receipt), logs)

                def approve(n):
                    write(call(owner, "approve", agent, n), generate.APPROVAL, agent, n, True)
                    state(n)

                def spend(dst, n, ok, after):
                    write(call(agent, "transferFrom", owner, dst, n), generate.TRANSFER, dst, n, ok)
                    if ok:
                        balances[owner] -= n
                        balances[dst] += n
                    state(after)

                state(0)
                approve(7)
                spend(agent, 8, False, 7)  # permission
                spend(other, 1, False, 7)  # credit overflow
                spend(owner, 3, True, 4)  # self, permission consumed
                spend(agent, 4, True, 0)
                approve(maximum)
                spend(owner, 7, False, maximum)  # balance, even on aliases
                spend(agent, 6, True, maximum if unlimited else maximum-6)
                bad = 2**160 + int(owner, 16)
                for tx in (call(owner, "allowance", bad, agent), call(owner, "allowance", owner, bad),
                           call(owner, "approve", bad, 0), call(agent, "transferFrom", bad, agent, 0),
                           call(agent, "transferFrom", owner, bad, 0)):
                    self.assertEqual(rpc.query(tx), (False, "0x"))


if __name__ == "__main__":
    unittest.main()
