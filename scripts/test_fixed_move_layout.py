"""Cost and replay regressions for the indexed local update scheduler."""
import os
import re
import unittest
from unittest.mock import patch

from allowance_fixture import chain, create, encode, word
from auto_tune import sandbox
from backend import constructor, fixed_dispatch, fixed_update_image, fixed_updates, generate, lift
from test_fixed_pairs import mixed


def catalogue(base=3, *, unlimited=True):
    opts = mixed(base, unlimited=unlimited)
    opts["updates"].rows["send"]["ack"] = True
    return opts


def compare(opts):
    with patch.object(fixed_updates, "indexed_log", return_value=False):
        archived = fixed_update_image.compile_runtime(**opts, expected_calls=100)
    return archived, fixed_update_image.compile_runtime(**opts, expected_calls=100)


def paths(image):
    return tuple(lift.guarded(image.code, image.body_pc[i], arithmetic=True, memory_arithmetic=True)
                 for i in image.action_indices)


def first_branch(trace):
    match = re.search(r"\.branch (\d+)", trace)
    return match and int(match[1])


class MoveLayout(unittest.TestCase):
    def test_shared_and_private(self):
        for base, unlimited in ((3, True), (2**160, False)):
            opts = catalogue(base, unlimited=unlimited)
            archived, joint = compare(opts)
            hot = fixed_update_image.compile_runtime(**opts, call_weights={"transferFrom": 100_000})
            topic = bytes.fromhex(generate.TRANSFER[2:])
            self.assertEqual([img.code.count(topic) for img in (archived, joint, hot)], [2, 1, 2])
            self.assertLessEqual(len(joint.code), len(archived.code) - 90)
            self.assertLess(fixed_dispatch.deployment(joint.code, None),
                            fixed_dispatch.deployment(archived.code, None))
            for image in (archived, joint, hot):
                self.assertEqual(image, fixed_update_image.compile_runtime(**opts, match_code=image.code))
            for image in (joint, hot):
                grant, spend, direct = paths(image)
                self.assertEqual([t.count(".input") for t in (grant, spend, direct)], [2, 3, 2])
                self.assertEqual([t.count(".store") for t in (grant, spend, direct)], [1, 3, 2])
                self.assertIn(".logFrom 3 2", grant)
                self.assertIn(".logFrom 3 2", spend)
                self.assertIn(".log 3", direct)
                self.assertEqual(".go " in spend, image is joint)

    def test_shared_indexed(self):
        build = fixed_update_image.compile_runtime
        for base, unlimited in ((3, False), (2**160, True)):
            opts = catalogue(base, unlimited=unlimited)
            for n in (100, 100_000):
                args = dict(expected_calls=n, zero_transfer_percent=20, compact_debits=True, fuse_widths=True)
                prior = build(**opts, **args)
                selected = build(**opts, **args, compact_indexed=True)
                self.assertEqual(selected, build(**opts, match_code=selected.code))
                grant, spend, direct = paths(selected)
                self.assertIn(".logFrom 3 2", grant)
                self.assertEqual(".go " in grant, n == 100)
                self.assertEqual(".binary .div" in spend, unlimited)
                self.assertNotIn(".binary .div", grant + direct)
                if n == 100:
                    self.assertLess(len(selected.code), len(prior.code))
                else:
                    self.assertEqual(selected.code.count(generate.push(1 << 161)), 3)
                    self.assertIsNotNone(first_branch(spend))
                    self.assertEqual(first_branch(spend), first_branch(direct))
                    self.assertEqual(len(selected.code), len(prior.code) + 3 * 17 - 3 - (2 if unlimited else 0))
            opts["updates"].rows["approve"]["ack"] = False
            self.assertNotIn(".go ", paths(build(**opts, expected_calls=100, compact_indexed=True))[0])
        with self.assertRaisesRegex(ValueError, "compact indexed"):
            build(**opts, compact_indexed=1)

    def test_size_keys(self):
        build = fixed_update_image.compile_runtime
        for base, unlimited in ((3, True), (2**160, False)):
            opts = catalogue(base, unlimited=unlimited)
            for n, pct in ((100, 0), (100, 20), (100_000, 20)):
                opts2 = dict(**opts, expected_calls=n, zero_transfer_percent=pct,
                             compact_debits=True, fuse_widths=True, compact_pairs=True,
                             compact_indexed=True, early_topic=True)
                prior = build(**opts2)
                new = build(**opts2, size_keys=True)
                self.assertLess(len(new.code), len(prior.code))
                self.assertEqual(new, build(**opts, match_code=new.code))
                self.assertEqual(prior, build(**opts, match_code=prior.code))
                grant, spend, direct = paths(new)
                self.assertIn(".msize", grant)
                self.assertIn(".msize", spend)
                self.assertIn(".log 3", direct)
                if n == 100:
                    self.assertIn(".msize", direct)
                    self.assertEqual(new.code.count(bytes.fromhex("2059609b1b17")), 3)
                else:
                    self.assertEqual(new.code.count(generate.push(1 << 161)), 3)
            with self.assertRaisesRegex(ValueError, "size_keys"):
                build(**opts, match_code=new.code, size_keys=True)
            with self.assertRaisesRegex(ValueError, "size_keys"):
                build(**opts, size_keys=1)

    def test_late_log_window_and_archive(self):
        build = fixed_update_image.compile_runtime
        for base, unlimited in ((3, True), (2**160, False)):
            opts = catalogue(base, unlimited=unlimited)
            args = dict(**opts, expected_calls=100, zero_transfer_percent=20, compact_debits=True,
                        fuse_widths=True, compact_pairs=True, compact_indexed=True,
                        early_topic=True, size_keys=True)
            archived = build(**args, late_windows=False)
            with self.assertRaisesRegex(ValueError, "late_windows"):
                build(**opts, match_code=archived.code, late_windows=False)
            with self.assertRaisesRegex(ValueError, "late_windows"):
                build(**args, late_windows=0)
            selected = build(**args)
            self.assertEqual(len(selected.code) + 7, len(archived.code))
            self.assertEqual(selected.code.count(bytes.fromhex("599081526020")), 1)
            for image in (archived, selected):
                self.assertEqual(image, build(**opts, match_code=image.code))
                self.assertIn(".log 3", paths(image)[2])

    def test_early_topic(self):
        build = fixed_update_image.compile_runtime
        for base, pct in ((3, 20), (2**160, 0)):
            opts = catalogue(base, unlimited=bool(pct))
            args = dict(expected_calls=100, zero_transfer_percent=pct, compact_debits=True, fuse_widths=True,
                        compact_pairs=bool(pct), compact_indexed=True)
            old = build(**opts, **args)
            new = build(**opts, **args, early_topic=True)
            self.assertEqual(len(old.code), len(new.code))
            self.assertIn(b"\x5b\x91\xa3", old.code)
            self.assertIn(b"\x91\x5b\xa3", new.code)
            grant, delegated, direct = paths(new)
            self.assertIn(".logFrom 3 2", grant)
            self.assertIn(".logFrom 3 2", delegated)
            self.assertIn(".log 3", direct)
            self.assertEqual(old, build(**opts, match_code=old.code))
            self.assertEqual(new, build(**opts, match_code=new.code))
            with self.assertRaisesRegex(ValueError, "early_topic"):
                build(**opts, match_code=new.code, early_topic=True)
            opts["updates"].rows["approve"]["ack"] = False
            self.assertEqual(build(**opts, **args), build(**opts, **args, early_topic=True))

    def test_pair_read_anchor(self):
        # Keep this a purely local table, with a different declaration
        # order and balance base than the standalone Token example.
        opts = catalogue(3)
        opts.pop("sends")
        opts["methods"].pop("mint")
        build = fixed_update_image.compile_runtime
        names = list(opts["methods"])
        options = dict(compact_debits=True, fuse_widths=True, compact_indexed=True, mixed_jumps=True)
        tail = bytes.fromhex("5b545f5260205ff3")
        for zero in (0, 20):
            args = dict(options, expected_calls=50, zero_transfer_percent=zero)
            prior = build(**opts, **args)
            image = build(**opts, **args, compact_pairs=True)
            self.assertLess(fixed_dispatch.deployment(image.code, None), fixed_dispatch.deployment(prior.code, None))
            for compiled in (prior, image):
                self.assertEqual(compiled, build(**opts, match_code=compiled.code))
            anchor = image.code.index(tail)
            for name in ("balanceOf", "totalSupply"):
                self.assertIn(f".go {anchor} ", lift.trace(image.code, image.body_pc[names.index(name)]))
            _, start = lift.width_tests(image.code, image.body_pc[names.index("allowance")])
            read = lift.read_memory(image.code, start)
            self.assertIn(".hashPair", read)
            self.assertIn(".next .label, .next .load", read)
            # test_pair_replay also checks Lean rejects a mutated shift.
            for needle in ("2083609c1b17", "2082609c1b17"):
                self.assertIn(bytes.fromhex(needle), image.code)

        hot = build(**opts, **options, expected_calls=100_000, compact_pairs=True)
        self.assertNotIn(tail, hot.code)
        self.assertEqual(hot.code.count(generate.push(1 << 161)), 3)
        self.assertEqual(hot, build(**opts, match_code=hot.code))
        with self.assertRaisesRegex(ValueError, "compact pairs"):
            build(**opts, compact_pairs=1)

    def test_move_getter_anchor(self):
        opts = catalogue(3)
        opts.pop("sends")
        opts["methods"].pop("mint")
        build = fixed_update_image.compile_runtime
        names = list(opts["methods"])
        options = dict(expected_calls=50, compact_debits=True, fuse_widths=True,
                       compact_indexed=True, mixed_jumps=True, compact_pairs=True, place_methods=True)
        for name in ("balanceOf", "totalSupply", "allowance"):
            args = dict(options, call_weights={name: 100})
            old = build(**opts, **args)
            new = build(**opts, **args, place_getters=True)
            self.assertEqual(old == new, name == "allowance")
            self.assertEqual(len(old.code), len(new.code))
            self.assertEqual(new, build(**opts, match_code=new.code))
            anchor = new.code.index(bytes.fromhex("5b545f5260205ff3"))
            for ordinary in ("balanceOf", "totalSupply"):
                path = lift.trace(new.code, new.body_pc[names.index(ordinary)])
                self.assertEqual(f".go {anchor} " in path, ordinary != name)
            _, start = lift.width_tests(new.code, new.body_pc[names.index("allowance")])
            read = lift.read_memory(new.code, start)
            self.assertEqual(f".go {anchor}," in read, name != "allowance")
            self.assertIn(".hashPair", read)
            if name != "allowance":
                edited = bytearray(new.code)
                jump = edited.index(generate.push(anchor) + bytes([0x56]), start)
                edited[jump + 1] += 1  # No JUMPDEST at the SLOAD instruction
                with self.assertRaisesRegex(ValueError, "invalid jump"):
                    lift.read_memory(edited, start)
        with self.assertRaisesRegex(ValueError, "place getters"):
            build(**opts, place_getters=1)

    def test_hot_pair_key(self):
        opts = catalogue()
        build = fixed_update_image.compile_runtime
        mask = generate.push(1 << 161)
        for name in ("approve", "transferFrom", "allowance", "send", "0x00001234"):
            hot = build(**opts, call_weights={name: 100_000}, compact_indexed=True)
            self.assertEqual(hot, build(**opts, match_code=hot.code))
            self.assertEqual(hot.code.count(mask), int(name in ("approve", "allowance", "transferFrom")))
            if name in ("send", "0x00001234"):
                continue
            start = hot.body_pc[list(opts["methods"]).index(name)]
            pc = hot.code.index(mask, start)
            damaged = hot.code[:pc+1] + b"\x03" + hot.code[pc+2:]
            with self.assertRaisesRegex(ValueError, "differs"):
                build(**opts, match_code=damaged)
        cold = build(**opts, call_weights={"approve": 500}, compact_indexed=True)
        self.assertNotIn(mask, cold.code)

    def test_shared_width_guard(self):
        build = fixed_update_image.compile_runtime
        for base, unlimited in ((3, False), (2**160, True)):
            opts = catalogue(base, unlimited=unlimited)
            for n in (100, 100_000):
                options = dict(expected_calls=n, zero_transfer_percent=20, compact_debits=True)
                separate = build(**opts, **options)
                fused = build(**opts, **options, fuse_widths=True)
                self.assertEqual(fused, build(**opts, match_code=fused.code))
                self.assertEqual(separate, build(**opts, match_code=separate.code))
                self.assertLessEqual(len(fused.code), len(separate.code) - 10)
                for i in (3, 4):
                    pc = fused.body_pc[i]
                    self.assertEqual(lift.width_tests(fused.code, pc), (["⟨.pair 4 36,160⟩"], pc+13))
                    damaged = fused.code[:pc+6] + b"\x16" + fused.code[pc+7:]
                    self.assertEqual(lift.width_tests(damaged, pc), ([], pc))
                self.assertTrue(fused.code.startswith(lift.LOCAL, fused.body_pc[4]+13))
                self.assertIn(".hashPair", lift.read_memory(fused.code, fused.body_pc[3]+13))
        with self.assertRaisesRegex(ValueError, "differs"):
            build(**opts, match_code=damaged)
        with self.assertRaisesRegex(ValueError, "fuse widths"):
            build(**opts, fuse_widths=1)

    def test_debit_before_sub(self):
        build = fixed_update_image.compile_runtime
        for base, unlimited in ((3, False), (2**160, True)):
            opts = catalogue(base, unlimited=unlimited)
            for n in (100, 100_000):
                for z in (0, 20):
                    args = dict(expected_calls=n, zero_transfer_percent=z)
                    old = build(**opts, **args)
                    opt = build(**opts, **args, compact_debits=True)
                    self.assertLess(len(opt.code), len(old.code))
                    self.assertEqual(opt, build(**opts, match_code=opt.code))
                    self.assertEqual(old, build(**opts, match_code=old.code))
                    grant, delegated, direct = paths(opt)
                    self.assertNotIn(".binary .sub", grant)
                    self.assertEqual(delegated.count(".deny "), 2)
                    self.assertEqual(delegated.count(".binary .sub"), 2)
                    self.assertEqual(direct.count(".binary .sub"), 1)
                    self.assertEqual(delegated.count(".calc .add "), 1)
                    # The static-mode barrier stays after ABI validation
                    # and before any business predicate in either layout.
                    for i, width in ((4, 18), (5, 9)):
                        self.assertTrue(opt.code.startswith(lift.LOCAL, opt.body_pc[i] + width))
        with self.assertRaisesRegex(ValueError, "compact debit"):
            build(**opts, compact_debits=1)

    def test_zero_forecast(self):
        for unlimited in (False, True):
            opts = catalogue(unlimited=unlimited)
            compile = fixed_update_image.compile_runtime
            for n in (0, 1):
                self.assertEqual(compile(**opts, expected_calls=n),
                                 compile(**opts, expected_calls=n, zero_transfer_percent=100))
            for n, topics in ((100, 1), (100_000, 2)):
                out = compile(**opts, expected_calls=n, zero_transfer_percent=20)
                self.assertEqual(out.code.count(bytes.fromhex(generate.TRANSFER[2:])), topics)
                self.assertEqual(out, compile(**opts, match_code=out.code))
                grant, delegated, direct = paths(out)
                self.assertNotIn(".branch ", grant)
                for trace, writes in ((delegated, 3), (direct, 2)):
                    self.assertEqual(trace.count(".branch "), 1)
                    self.assertEqual(trace.count(".log"), 2)
                    self.assertEqual(trace.count(".store"), writes)
            default = compile(**opts, call_weights={"approve": 200})
            self.assertEqual(default, compile(**opts, call_weights={"approve": 200}, zero_transfer_percent=100))
        for percent in (-1, 101, True, 1.5):
            with self.assertRaisesRegex(ValueError, "percentage"):
                compile(**opts, expected_calls=100, zero_transfer_percent=percent)
        with self.assertRaisesRegex(ValueError, "requires"):
            compile(**opts, zero_transfer_percent=10)

    def test_distinct_exits(self):
        for difference in ("ack", "base", "order", "tag"):
            opts = catalogue()
            row = opts["updates"].rows["send"]
            log, = row["logs"]
            if difference == "ack":
                row["ack"] = False
            elif difference == "base":
                row["senderBase"] += 1
            elif difference == "order":
                log["args"][:2] = reversed(log["args"][:2])
            else:
                log["tag"] = 123
            with self.subTest(difference=difference):
                self.assertNotIn(".go ", paths(fixed_update_image.compile_runtime(**opts))[1])
                hot = fixed_update_image.compile_runtime(**opts, compact_indexed=True,
                                                         zero_transfer_percent=20, expected_calls=100_000)
                _, spend, direct = paths(hot)
                self.assertIsNotNone(first_branch(spend))
                self.assertNotEqual(first_branch(spend), first_branch(direct))

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_cancun(self):
        opts = catalogue()
        with sandbox() as (rpc, _, _):
            owner, agent = rpc.call("eth_accounts")[:2]

            def exercise(code):
                at = create(rpc, owner, code, constructor.creation(code, types=[], bindings=[]))
                rpc.call("anvil_setStorageAt", at, "0x"+word(3+int(owner, 16)), "0x"+word(20))
                gas = []
                for name, caller, args, topic in (
                        ("send", owner, (agent, 1), generate.TRANSFER),
                        ("send", owner, (owner, 0), generate.TRANSFER),
                        ("transferFrom", agent, (owner, agent, 0), generate.TRANSFER),
                        ("approve", owner, (agent, 5), generate.APPROVAL),
                        ("transferFrom", agent, (owner, owner, 2), generate.TRANSFER),
                        ("transferFrom", agent, (owner, agent, 3), generate.TRANSFER)):
                    data = f"0x{opts['methods'][name][0]:08x}" + encode(args)
                    tx = {"to": at, "data": data, "gas": hex(200_000), "from": caller}
                    self.assertEqual(rpc.query(tx), (True, "0x"+word(1)))
                    rc = rpc.send(tx)
                    self.assertEqual(rc["status"], "0x1")
                    topics = [topic, "0x"+word(owner), "0x"+word(args[-2])]
                    self.assertEqual(chain.logs(rc), [dict(address=at, data="0x"+word(args[-1]), topics=topics)])
                    gas.append(int(rc["gasUsed"], 16))
                for user, amount in ((owner, 16), (agent, 4)):
                    self.assertEqual(rpc.call("eth_getStorageAt", at, hex(3+int(user, 16)), "latest"),
                                     "0x"+word(amount))
                return gas

            old, new = (exercise(image.code) for image in compare(opts))
            self.assertTrue(all(a <= b for a, b in zip(new, old, strict=True)), (old, new))
            self.assertLess(sum(new), sum(old))
            for n in (100, 100_000):
                image = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20)
                forecast = exercise(image.code)
                self.assertLess(forecast[1], new[1] - 2000)
                self.assertLess(forecast[2], new[2] - 6000)
                short = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20,
                                                          compact_debits=True)
                gas = exercise(short.code)
                self.assertTrue(all(a <= b for a, b in zip(gas, forecast, strict=True)))
                self.assertLess(sum(gas), sum(forecast))
                fused = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20,
                                                          compact_debits=True, fuse_widths=True)
                baseline = exercise(fused.code)
                savings = [a - b for a, b in zip(gas, baseline, strict=True)]
                self.assertEqual(savings, [0, 0, 16, 0, 16, 16])
                joined = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20,
                                                           compact_debits=True, fuse_widths=True, compact_indexed=True)
                pairs = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20,
                                                           compact_debits=True, fuse_widths=True, compact_indexed=True,
                                                           compact_pairs=True)
                measured = exercise(joined.code)
                self.assertEqual(exercise(pairs.code), measured)
                early = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20,
                                                           compact_debits=True, fuse_widths=True, compact_indexed=True,
                                                           compact_pairs=True, early_topic=True)
                early_gas = exercise(early.code)
                sized = fixed_update_image.compile_runtime(**opts, expected_calls=n, zero_transfer_percent=20,
                                                           compact_debits=True, fuse_widths=True, compact_indexed=True,
                                                           compact_pairs=True, early_topic=True, size_keys=True)
                size_savings = [a - b for a, b in zip(early_gas, exercise(sized.code), strict=True)]
                # At low volume both debits share the late LOG frame. The
                # first three calls pay four extra gas and the nonzero
                # delegated paths save seven. A hot layout splits the exits.
                self.assertEqual(size_savings, [-3, -3, -3, 4, 11, 11] if n == 100 else [0, 0, 0, 3, 3, 3])
                topic_savings = [a - b for a, b in zip(measured, early_gas, strict=True)]
                self.assertEqual(topic_savings, [0, 0, 0, 3 if n == 100 else 0, 0, 0])
                deltas = [a - b for a, b in zip(measured, baseline, strict=True)]
                self.assertEqual(deltas, [1, 1, 1, 15, -1, -1] if n == 100 else [0, 0, -4, -6, -22, -22])


if __name__ == "__main__":
    unittest.main()
