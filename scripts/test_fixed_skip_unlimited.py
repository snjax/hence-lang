"""Replay and run the indexed subFinite branch without trusting its build hint."""
import os
import unittest

from allowance_fixture import chain, create, encode, word
from auto_tune import sandbox
from backend import constructor, fixed_dispatch, fixed_updates, generate
from backend.fixed_update_image import compile_runtime as build
from test_fixed_move_layout import catalogue
from test_fixed_pairs import plans


def local(base):
    opts = catalogue(base)
    opts.pop("sends")
    del opts["methods"]["mint"]
    return opts


# Shared balance code, a relocated shared block, and private balance code
# with a separate zero-amount exit. No name is part of the optimizer's rule.
CASES = (
    (3, dict(expected_calls=100)),
    (256, dict(expected_calls=100, guarded=False, compact_indexed=True, compact_pairs=True,
               compact_debits=True, size_keys=True, packed_entry=True, stack_windows=True, fuse_widths=True)),
    (2**160, dict(call_weights={"transferFrom": 100_000}, zero_transfer_percent=20, compact_debits=True)),
)
SPLIT = bytes.fromhex("805480600101")  # DUP1 SLOAD DUP1 PUSH1 1 ADD


class SkipUnlimited(unittest.TestCase):
    def test_ordered_grants(self):
        opts = local(3)
        grant, spend = [opts["updates"].rows[name] for name in ("approve", "transferFrom")]
        rows = {"permit": grant, "take": spend}
        methods = {"permit": (1, 2, False), "take": (2, 3, False)}

        def data(tag, *args):
            return tag.to_bytes(4, "big") + b"".join(n.to_bytes(32, "big") for n in args)

        give = data(1, 7, 2**256 - 1)
        move = data(2, 5, 8, 1)
        history = [(0, 7, 0, move), (0, 5, 0, give + b"x"), (1, 7, 0, move),
                   (0, 6, 0, move), (0, 7, 0, move + b"x"), (0, 7, 0, data(2, 5, 8, 0)),
                   (0, 7, 1, move), (0, 7, 0, data(2, 5, 2**160, 0)), (0, 7, 0, move[:-1]),
                   (0, 5, 0, data(1, 7, 6)), (0, 5, 1, give), (0, 5, 0, data(1, 2**160+7, 2**256-1)),
                   (0, 7, 0, data(2, 5, 8, 0))]
        self.assertEqual(fixed_updates.allowance_mix(rows, methods, history[:4]), {})
        mix = fixed_updates.allowance_mix(rows, methods, history)
        self.assertEqual(mix, {"take": fixed_updates.AllowanceMix(9, 2, 4, 1, 1)})
        self.assertEqual(mix["take"].savings(fixed_updates.MoveLayout()) * 9, 210)
        self.assertEqual(mix["take"].savings(fixed_updates.MoveLayout(("join", False), "zero")) * 9, 115)

    def test_break_even(self):
        opts = local(3)
        opts.update(compact_indexed=True, compact_debits=True, invert_max=True,
                    call_weights={"approve": 1, "transferFrom": 9})
        stats = {"transferFrom": fixed_updates.AllowanceMix(9, 2, 7)}
        for count, skip in ((10, False), (100000, True)):
            chosen = build(**opts, expected_calls=count, allowance_mix=stats)
            self.assertEqual(chosen, build(**opts, expected_calls=count, skip_unlimited=skip))
            self.assertNotEqual(chosen, build(**opts, expected_calls=count, skip_unlimited=not skip))
            self.assertEqual(chosen, build(**local(3), match_code=chosen.code))
            with self.assertRaisesRegex(ValueError, "allowance_mix"):
                build(**local(3), match_code=chosen.code, allowance_mix=stats)

    def test_match_code(self):
        for base, options in CASES:
            with self.subTest(base=base):
                opts = local(base)
                previous = build(**opts, **options)
                self.assertEqual(previous, build(**opts, **options, skip_unlimited=False))
                new = build(**opts, **options, skip_unlimited=True)
                self.assertNotEqual(previous.code, new.code)
                self.assertIn(SPLIT, new.code)
                for image in (previous, new):
                    self.assertEqual(image, build(**opts, guarded=image.guarded, match_code=image.code))

    def test_complement(self):
        prefix = bytes.fromhex("80548019")
        for base, options in CASES:
            for skip in (False, True):
                with self.subTest(base=base, skip=skip):
                    options = dict(options, compact_indexed=True, skip_unlimited=skip)
                    opts = local(base)
                    previous = build(**opts, **options)
                    image = build(**opts, **options, invert_max=True)
                    self.assertIn(prefix, image.code)
                    self.assertLessEqual(len(image.code), len(previous.code)-2)
                    self.assertEqual(image, build(**opts, guarded=image.guarded, match_code=image.code))
                    wrong = image.code.replace(prefix, prefix[:-1] + b"\x15", 1)
                    with self.assertRaisesRegex(ValueError, "runtime.hex differs"):
                        build(**opts, guarded=image.guarded, match_code=wrong)
        for bad in (None, 1, "false"):
            with self.assertRaisesRegex(ValueError, "invert_max"):
                build(**opts, invert_max=bad)
        with self.assertRaisesRegex(ValueError, "invert_max"):
            build(**opts, match_code=image.code, invert_max=True)

    def test_early_allowance(self):
        for base, options in CASES:
            opts = local(base)
            flags = dict(options, compact_indexed=True, compact_debits=True, invert_max=True)
            original = build(**opts, **flags)
            early = build(**opts, **flags, early_allowance=True)
            self.assertIn(bytes.fromhex("805480195f108304"), original.code)
            prefix = bytes.fromhex("8054828110")
            self.assertIn(prefix, early.code)
            self.assertEqual(len(original.code), len(early.code))
            self.assertEqual(original.code.count(0), early.code.count(0))
            for image in (original, early):
                self.assertEqual(image, build(**opts, guarded=image.guarded, match_code=image.code))
            wrong = early.code.replace(prefix, prefix[:-1] + b"\x11", 1)
            with self.assertRaisesRegex(ValueError, "runtime.hex differs"):
                build(**opts, guarded=early.guarded, match_code=wrong)
            for disabled in (dict(skip_unlimited=True), dict(compact_debits=False), dict(invert_max=False)):
                hints = flags | disabled
                self.assertEqual(build(**opts, **hints), build(**opts, **hints, early_allowance=True))
        with self.assertRaisesRegex(ValueError, "early_allowance"):
            build(**opts, match_code=early.code, early_allowance=True)

    def test_branch_pricing(self):
        for unlimited in (True, False):
            rows = catalogue(unlimited=unlimited)["updates"].rows
            for reverse in (False, True):
                joins, costs = fixed_updates.joint_moves(rows, delegated_first=reverse, skip_unlimited=True)
                self.assertEqual(costs["transferFrom"], -15 + 11 * reverse + unlimited)
                _, gains = fixed_updates.zero_moves(rows, joins, 20, skip_unlimited=True)
                self.assertEqual(gains["transferFrom"], (44 - unlimited) * 20 - 30)
                _, baseline = fixed_updates.zero_moves(rows, joins, 20)
                self.assertEqual(baseline["transferFrom"], 44 * 20 - 30)

    def test_weighted_tail(self):
        opts = local(3)
        flags = dict(compact_debits=True, compact_indexed=True, size_keys=True)

        def at(calls):
            return build(**opts, **flags, skip_unlimited=True, call_weights={"transferFrom": calls})

        # The two images have identical routing. A shared tail costs 14
        # gas on finite success and only 3 at MAX. Price the larger cost.
        shared, private = at(900), at(1400)
        self.assertEqual(shared.encoding, private.encoding)
        self.assertEqual(shared.code.count(bytes.fromhex(generate.TRANSFER[2:])), 1)
        self.assertEqual(private.code.count(bytes.fromhex(generate.TRANSFER[2:])), 2)
        delta = fixed_dispatch.deployment(private.code, None) - fixed_dispatch.deployment(shared.code, None)
        self.assertEqual(at((delta - 1) // 14), shared)
        self.assertEqual(at((delta + 13) // 14), private)
        for image in (shared, private):
            self.assertEqual(build(**opts, match_code=image.code), image)
        if os.environ.get("FIXED_ANVIL") == "1":
            with sandbox() as (rpc, _, _):
                costs = []
                for n in (900, 1400):
                    params = dict(flags, call_weights={"transferFrom": n})
                    costs.append(self.exercise(rpc, opts, 3, params, True, detailed=True))
                # Allowance failure, then balance failure and success
                # with finite allowance, followed by both paths at MAX.
                self.assertEqual([a - b for a, b in zip(*costs, strict=True)], [6, 17, 14, 6, 3])

    def test_guard(self):
        _, spend = plans(unlimited=True)
        updates = fixed_updates.Updates([spend, dict(spend, name="debit", selector=0xAABBCCDD)])
        code = build(updates, skip_unlimited=True).code
        self.assertEqual(code.count(SPLIT), 2)
        self.assertEqual(build(updates, match_code=code).code, code)
        # Branching on allowance + 2 would exempt MAX-1 instead of MAX.
        wrong = code.replace(SPLIT, SPLIT[:-2] + b"\x02\x01", 1)
        with self.assertRaisesRegex(ValueError, "runtime.hex differs"):
            build(updates, match_code=wrong)
        for bad in (None, 1, "false"):
            with self.assertRaisesRegex(ValueError, "skip_unlimited"):
                build(updates, skip_unlimited=bad)
        with self.assertRaisesRegex(ValueError, "skip_unlimited"):
            build(updates, match_code=code, skip_unlimited=True)
        for opts in (plans(unlimited=False), plans(unlimited=True, events=False)):
            other = fixed_updates.Updates(opts)
            self.assertEqual(build(other), build(other, skip_unlimited=True))

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_cancun(self):
        with sandbox() as (rpc, _, _):
            for base, options in CASES:
                with self.subTest(base=base):
                    opts = local(base)
                    flags = dict(options, compact_indexed=True, compact_debits=True, invert_max=True)
                    older, early = (self.exercise(rpc, opts, base, dict(flags, early_allowance=flag),
                                                  False, detailed=True) for flag in (False, True))
                    self.assertEqual([a-b for a, b in zip(older, early, strict=True)], [22, 0, 0, 0, 0])
                    before, after = [self.exercise(rpc, opts, base, options, flag) for flag in (False, True)]
                    self.assertLess(after, before)
                    for skip in (False, True):
                        compact = dict(options, compact_indexed=True)
                        old = self.exercise(rpc, opts, base, compact, skip)
                        new = self.exercise(rpc, opts, base, dict(compact, invert_max=True), skip)
                        self.assertLess(new, old)

    def exercise(self, rpc, opts, base, options, skip, *, detailed=False):
        code = build(**opts, **options, skip_unlimited=skip).code
        owner, agent, dst = rpc.call("eth_accounts")[:3]
        token = create(rpc, owner, code, constructor.creation(code, types=[], bindings=[]))
        rpc.call("anvil_setStorageAt", token, "0x"+word(base+int(owner, 16)), "0x"+word(10))
        maximum = 2**256 - 1

        def tx(sender, method, *args):
            data = f"0x{opts['methods'][method][0]:08x}" + encode(args)
            return {"from": sender, "to": token, "data": data, "gas": hex(300000)}

        def check(amount):
            self.assertEqual(rpc.query(tx(dst, "allowance", owner, agent)), (True, "0x"+word(amount)))

        def grant(n):
            self.assertEqual(rpc.send(tx(owner, "approve", agent, n))["status"], "0x1")
            check(n)

        def spend(who, n, ok, amount, stores):
            call = tx(agent, "transferFrom", owner, who, n)
            self.assertEqual(rpc.query(call), (ok, "0x"+(word(1) if ok else "")))
            # Trace before sending. The default Anvil node does not retain steps.
            trace = rpc.call("debug_traceCall", call, "latest", {"disableMemory": True, "disableStorage": True})
            ops = [op["op"] for op in trace["structLogs"]]
            self.assertIn("JUMPI", ops)
            self.assertEqual(ops.count("SSTORE"), stores)
            receipt = rpc.send(call)
            self.assertEqual(receipt["status"], hex(int(ok)))
            topics = [generate.TRANSFER, "0x"+word(owner), "0x"+word(who)]
            self.assertEqual(chain.logs(receipt), [dict(address=token, data="0x"+word(n), topics=topics)] if ok else [])
            check(amount)
            return int(receipt["gasUsed"], 16)

        grant(1)
        denied = spend(dst, 2, False, 1, 0)
        grant(maximum-1)
        spend(owner, maximum, False, maximum-1, 0)
        low = spend(owner, 11, False, maximum-1, 1)
        finite = spend(owner, 2, True, maximum-3, 3)
        grant(maximum)
        writes = 0 if skip else 1
        spend(dst, 0, True, maximum, 0 if options.get("zero_transfer_percent") else 2+writes)
        spend(owner, maximum, False, maximum, writes)
        insufficient = spend(owner, 11, False, maximum, writes)
        spend(owner, 10, True, maximum, 2+writes)
        gas = spend(dst, 4, True, maximum, 2+writes)
        self.assertEqual(rpc.query(tx(dst, "balanceOf", owner)), (True, "0x"+word(6)))
        self.assertEqual(rpc.query(tx(dst, "balanceOf", dst)), (True, "0x"+word(4)))
        return (denied, low, finite, insufficient, gas) if detailed else gas


if __name__ == "__main__":
    unittest.main()
