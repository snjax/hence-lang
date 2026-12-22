"""PC-relative selector tables, measured charges and independent byte checks."""
from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from test_fixed_dispatch import ROOT, getters
from auto_tune import sandbox
import fixed_project
import fixed_views as views
from backend import constructor, fixed, fixed_dispatch, fixed_packed, fixed_updates, lift
from backend.fixed_update_image import compile_runtime

TAGS = [1, 2, 3, 4, 6, 8]


def table():
    return getters(TAGS, guarded=False, packed_entry=True, expected_calls=100)


class Packed(unittest.TestCase):
    def test_multiple_moduli(self):
        # Unknown selector 11 collides with 3 modulo 8, but is a cheap
        # empty cell modulo 11. Search every divisor even with shared code.
        weights = {f"g{i}": 10000 for i in range(len(TAGS))} | {"0x0000000b": 1000}
        args = dict(guarded=False, packed_entry=True, call_weights=weights)
        with patch.object(fixed_packed, "_source", wraps=fixed_packed._source) as blocks, \
             patch.object(fixed_packed, "_relocate", wraps=fixed_packed._relocate) as trials, \
             patch.object(fixed_packed, "divisors", wraps=fixed_packed.divisors) as searches:
            result = getters(TAGS, **args)
            self.assertEqual(searches.call_count, 1)
            self.assertGreater(trials.call_count, blocks.call_count)
        self.assertEqual((result.encoding, result.mode), ("packed", 11))
        self.assertEqual(getters(TAGS, guarded=False, match_code=result.code), result)

        variants = fixed_packed.variants

        def independent(body, methods, names, moduli):
            for n in moduli:
                yield from variants(body, methods, names, (n,))

        with patch.object(fixed_packed, "variants", independent):
            self.assertEqual(getters(TAGS, **args), result)

    def test_cold_debit_pricing(self):
        # A different selector, storage base and finite or unlimited
        # allowance exercise the same rule. A wide layout lacks a packed
        # router and must keep the existing schedule.
        from test_fixed_pairs import mixed
        for base, unlimited in ((1, False), (256, True), (2**160, True)):
            opts = mixed(base, unlimited=unlimited)
            opts.pop("sends")
            del opts["methods"]["mint"]
            opts["updates"].rows["send"]["ack"] = True
            layout = views.automatic_layout(paired=True, remote=False, require_guard=False, guided=False)
            legacy = compile_runtime(**opts, **layout)
            baseline = compile_runtime(**opts, **layout, reuse_amount=True)
            cold = compile_runtime(**opts, **layout, reuse_amount=True, sink_static=True)
            carry = bytes.fromhex("80548201828110")
            self.assertEqual(baseline.code.count(carry), 1)
            self.assertEqual(len(legacy.code), len(baseline.code) + 1)
            for image in (legacy, baseline, cold):
                self.assertEqual(image, compile_runtime(**opts, guarded=False, match_code=image.code))
            if baseline.encoding != "packed":
                self.assertEqual(cold, baseline)
                continue
            self.assertNotEqual(cold, baseline)
            handler = bytes.fromhex("5b5f5f5d5f5ffd")
            self.assertEqual(cold.code.count(handler), 1)
            self.assertEqual(cold.code.count(carry), 1)
            broken = cold.code.replace(carry, bytes.fromhex("80548201828010"))
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                compile_runtime(**opts, guarded=False, match_code=broken)
            pc = cold.code.index(handler)
            self.assertLess(pc, 256)
            self.assertEqual(cold.code.count(bytes([0x60, pc, 0x57])), 2)
            damaged = cold.code.replace(handler, bytes.fromhex("5b5f5f505f5ffd"))
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                compile_runtime(**opts, guarded=False, match_code=damaged)

    def test_debit_branch_pricing(self):
        from test_fixed_pairs import mixed
        opts = mixed(1, unlimited=True)
        opts.pop("sends")
        del opts["methods"]["mint"]
        opts["updates"].rows["send"]["ack"] = True
        layout = views.automatic_layout(paired=True, remote=False, require_guard=False, guided=True)

        def build(volume, zeros=100):
            return compile_runtime(**opts, **layout, expected_calls=volume, zero_transfer_percent=zeros,
                                   reuse_amount=True, sink_static=True)

        self.assertEqual(fixed_updates.jump_savings(0), 14)
        self.assertEqual(fixed_updates.jump_savings(100), -8)
        # All moves are zero. Just below break-even, saving a deployed
        # ISZERO byte still outweighs the extra jump on a direct move.
        short, frequent = build(100), build(300)
        self.assertEqual(len(short.code) + 1, len(frequent.code))
        premium = fixed_dispatch.deployment(frequent.code, None) - fixed_dispatch.deployment(short.code, None)
        threshold = (len(opts["methods"]) * premium + 7) // 8
        self.assertEqual(build(threshold - 1), short)
        self.assertEqual(build(threshold), frequent)
        self.assertEqual(build(300, 25), short)
        for image in (short, frequent):
            self.assertEqual(image, compile_runtime(**opts, guarded=False, match_code=image.code))

        # Exchanging two real JUMPDESTs yields valid EVM jumps but sends a
        # nonzero amount directly to LOG3. Never accept that as a schedule.
        code = short.code
        start = code.index(bytes.fromhex("6024358061")) + 4
        branch = code[start:start+8]
        self.assertEqual(branch[::4], b"\x61\x61")
        self.assertEqual(branch[3::4], b"\x57\x56")
        broken = code[:start] + branch[4:7] + b"\x57" + branch[:3] + b"\x56" + code[start+8:]
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            compile_runtime(**opts, guarded=False, match_code=broken)
        if os.environ.get("FIXED_LEAN") == "1":
            # Bypass schedule matching and test the body proof itself.
            from test_source_book import SOURCE, check_lifted_barrier
            views.fixed._lake("build", views.fixed_source.MODULE, "Hence.IR.Auto.Batch.PairWrites",
                              "Hence.IR.Auto.Batch.PairLayout")
            renamed = SOURCE.read_bytes().replace(b"external transfer(", b"external send(")
            source = views.fixed_source.declarations(renamed)
            pc = short.body_pc[list(opts["methods"]).index("send")]
            check_lifted_barrier(source, 3, lift.guarded_reason(code, pc, delayed=True),
                                 lift.guarded_reason(broken, pc, delayed=True))

    def test_private_credit(self):
        # A high call count makes private tails cheaper than jumping to a
        # shared credit. A zero bypass may skip either credit at execution.
        from test_fixed_pairs import mixed
        opts = mixed(1)
        opts.pop("sends")
        del opts["methods"]["mint"]
        opts["updates"].rows["send"]["ack"] = True
        layout = views.automatic_layout(paired=True, remote=False, require_guard=False, guided=True)
        rows = opts["updates"].rows
        moves, _ = fixed_updates.joint_moves(rows)
        moves, _ = fixed_updates.joint_replies(rows, moves, early_topic=True)
        _, before = fixed_updates.cold_moves(rows, moves)
        _, after = fixed_updates.cold_moves(rows, moves, reuse_amount=True)
        # Only the two zero-amount cases benefit less from the bypass.
        delta = [a - b for a, b in zip(after, before, strict=True)]
        self.assertEqual([d for d in delta if d], [-3, -3])
        carry = bytes.fromhex("80548201828110")
        for percent in (0, 12, 100):
            args = dict(**opts, **layout, expected_calls=100_000, zero_transfer_percent=percent)
            old = compile_runtime(**args)
            image = compile_runtime(**args, reuse_amount=True)
            self.assertEqual(image.code.count(carry), 2)
            self.assertEqual(len(old.code), len(image.code) + 2)
            self.assertEqual(image, compile_runtime(**opts, guarded=False, match_code=image.code))

        # A third debit, with its own event, stays private even for the
        # smallest deployment. Reproduce the previous joint-only schedule
        # during build, then replay both byte sequences without any hints.
        row = deepcopy(opts["updates"].rows["send"])
        row.update(name="donate", selector=0xabbc1234)
        row["logs"][0]["tag"] = 331
        opts["updates"].rows["donate"] = row
        opts["methods"]["donate"] = (row["selector"], 2, False)
        args = dict(**opts, **layout, expected_calls=0, reuse_amount=True)
        offset = fixed_updates.move_amount_offset
        with patch.object(fixed_updates, "move_amount_offset", lambda r: None if r is row else offset(r)):
            old = compile_runtime(**args)
        image = compile_runtime(**args)
        self.assertEqual(old.code.count(carry), 1)
        self.assertEqual(image.code.count(carry), 2)
        for runtime in (old, image):
            self.assertEqual(runtime, compile_runtime(**opts, guarded=False, match_code=runtime.code))

    def test_cold_cost_bound(self):
        a = (bytes(32), 7, (), "packed", (2, 5))
        b = (bytes(33), *a[1:])
        price = fixed_dispatch.deployment(b[0], None) - fixed_dispatch.deployment(a[0], None)
        # A tie, a higher premium or a different table keeps the smaller
        # deployment. Just over the break-even point, prefer the shortcut.
        for offset in (-1, 0, 1):
            savings = [0, -20, 79, 2 * price + 20 + offset]
            self.assertEqual(fixed_dispatch.prefer_cold(a, b, None, savings), offset > 0)
            self.assertFalse(fixed_dispatch.prefer_cold(a, (b[0], 8, *b[2:]), None, savings))

    def test_forecast(self):
        out = table()
        self.assertEqual((out.encoding, out.mode), ("packed", 8))
        self.assertEqual(fixed_packed.prefix(out.code), out.mode)
        self.assertEqual(out, getters(TAGS, guarded=False, match_code=out.code))
        for i in (0, 5, 6, 11, 14 + out.mode, out.arms[0][1], len(out.code)-1):
            broken = out.code[:i] + bytes([out.code[i] ^ 1]) + out.code[i+1:]
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                getters(TAGS, guarded=False, match_code=broken)
        # A hot first hit favors a line, a hot empty cell favors another table.
        for weights, choice in [({"g0": 40}, "linear8"), ({"0x0000000b": 40}, "absolute")]:
            opts = dict(guarded=False, call_weights=weights, expected_calls=100000)
            best = getters(TAGS, packed_entry=True, **opts)
            self.assertEqual(best.encoding, choice)
            self.assertEqual(best, getters(TAGS, **opts))
        # A zero-suffixed tag could also be a short calldata hit.
        self.assertNotEqual(getters(TAGS + [256], guarded=False, packed_entry=True).encoding, "packed")
        with self.assertRaisesRegex(ValueError, "direct-entry"):
            getters(TAGS, packed_entry=True)
        with self.assertRaisesRegex(ValueError, "directEntry"):
            fixed_project.profiles({"providers": {"packedEntry": True}})
        hints = fixed_project.automatic_profiles(True, packed=True)
        prior = fixed_project.automatic_profiles(True, memory=True)
        self.assertTrue(hints["providers"].pop("packed_entry"))
        self.assertEqual(prior, hints)

    def test_distinct_layouts(self):
        from test_fixed_move_layout import catalogue, paths
        for base in (3, 256, 2**160):
            opts = catalogue(base)
            del opts["sends"]
            del opts["methods"]["mint"]
            image = compile_runtime(**opts, guarded=False, expected_calls=100, compact_indexed=True,
                                    compact_pairs=True, size_keys=True, fuse_widths=True, packed_entry=True)
            self.assertEqual(image, compile_runtime(**opts, guarded=False, match_code=image.code))
            self.assertEqual([p.count(".store") for p in paths(image)], [1, 3, 2])
            # Long addresses move the last landing beyond the reach of BYTE.
            self.assertEqual(image.encoding == "packed", base < 2**160)
            if image.encoding == "packed":
                self.assertEqual(image.mode, 11)

    def test_guarded_windows(self):
        from test_fixed_move_layout import catalogue, paths
        hints = fixed_project.automatic_profiles(True, cost=True, paired_client=True)["client"]
        self.assertTrue(hints.pop("stack_windows"))
        for base, horizon in ((3, 40), (256, 5000), (2**160, 40)):
            opts = catalogue(base, unlimited=base != 256)
            before, after = [compile_runtime(**opts, **hints, expected_calls=horizon, stack_windows=flag)
                             for flag in (False, True)]
            self.assertLess(fixed_dispatch.deployment(after.code, None), fixed_dispatch.deployment(before.code, None))
            self.assertTrue(after.guarded)
            self.assertEqual(after.code[:5], before.code[:5])
            for image in (before, after):
                self.assertEqual(compile_runtime(**opts, match_code=image.code), image)
                self.assertEqual([p.count(".store") for p in paths(image)], [1, 3, 2])
            if horizon == 40:
                # The permission update uses the scratch size twice and still
                # shares its exit. Alter a stack operand before the hash.
                i = after.code.index(bytes.fromhex("598359525960243580595f20")) + 1
                with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                    compile_runtime(**opts, match_code=after.code[:i] + b"\x84" + after.code[i+1:])

    def test_stack_repricing_and_byte_recovery(self):
        from test_fixed_move_layout import catalogue, paths
        hints = fixed_project.automatic_profiles(True, stack=True)
        self.assertTrue(hints["providers"].pop("stack_windows"))
        self.assertEqual(hints, fixed_project.automatic_profiles(True, packed=True))
        with self.assertRaisesRegex(ValueError, "directEntry"):
            fixed_project.profiles({"providers": {"stackWindows": True}})
        with self.assertRaisesRegex(ValueError, "direct-entry"):
            getters(TAGS, stack_windows=True)
        for base in (3, 256, 2**160):
            opts = catalogue(base, unlimited=base != 256)
            del opts["sends"]
            del opts["methods"]["mint"]
            hints = dict(expected_calls=100, compact_indexed=True, compact_debits=True, early_topic=True,
                         compact_pairs=True, size_keys=True, fuse_widths=True, packed_entry=True)
            old, new = [compile_runtime(**opts, guarded=False, **hints, stack_windows=v) for v in (False, True)]
            self.assertEqual(new.encoding, old.encoding)
            self.assertLess(fixed_dispatch.deployment(new.code, None), fixed_dispatch.deployment(old.code, None))
            self.assertEqual(new, compile_runtime(**opts, guarded=False, match_code=new.code))
            self.assertEqual([p.count(".store") for p in paths(new)], [1, 3, 2])
            self.assertIn(".dupTop", lift.trace(new.code, new.body_pc[1]))
            self.assertNotIn(".dupTop", lift.trace(old.code, old.body_pc[1]))

    def test_index_ranges(self):
        def one(width, **options):
            getters = fixed.Getters.parse([["index", 11, "uint256", width]])
            methods = {"index": (0xabcdef23, 1, True)}
            return compile_runtime(fixed_updates.Updates([]), getters=getters, methods=methods,
                                   order=methods, guarded=False, **options)

        self.assertEqual(one(511), one(511, stack_windows=True))
        out = one(256, stack_windows=True)
        self.assertLess(len(out.code), len(one(256).code))
        self.assertEqual(one(256, match_code=out.code), out)
        # Reject using the second stack word as the checked index.
        i = out.code.index(bytes.fromhex("6004358060"), out.body_pc[0]) + 3
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            one(256, match_code=out.code[:i] + b"\x81" + out.code[i+1:])

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_checked_bytes(self):
        out = table()
        rows = ", ".join(f"⟨{t}, {pc}⟩" for t, pc, *_ in out.arms)
        tag, pc, *_ = out.arms[0]
        source = [
            "import Hence.IR.FixedEntry", "open Hence IR",
            f"def p : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
            f"def c : EVM.Bytes := {list(out.code)}",
            "#guard GatedBucket.check c p true false",
            "#guard !(GatedBucket.check c p true true)",
            "#guard !(GatedBucket.check c p false false)",
            f"#guard !(FixedEntry.gate false c p ⟨{tag}, {pc}⟩ 36)",
            f"#guard !(Packed.check c {{p with methods := ⟨{tag + out.mode}, {pc+1}⟩ :: p.methods}})",
        ]
        # Header/table, occupied and empty cells, PC, revert, full selector and value.
        for i in (3, 5, 6, 11, 14+out.mode, 19+out.mode, pc-1, pc, pc+1, pc+2):
            source.append(f"#guard !(GatedBucket.check (c.set {i} {out.code[i] ^ 1}) p true false)")
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source="\n".join(source))

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_renamed_provider(self):
        program = ((ROOT / "examples/fixed/Token.lean").read_text()
                   .replace("contract Token ", "contract Units ")
                   .replace("transfer(", "send(").replace(" -= n unless max", " -= n"))
        views.build_modules(*views.MIXED, *views.address_modules(program))
        with TemporaryDirectory() as root:
            path = Path(root) / "Units.lean"
            path.write_text(program)
            for stack in (False, True):
                files = views.generate_package("build", path, None, "native", program, mixed_built=True,
                                               guarded=False, expected_calls=100, compact_debits=True,
                                               compact_indexed=True, compact_pairs=True, size_keys=True,
                                               place_methods=True, mixed_jumps=True, fuse_widths=True,
                                               early_topic=True, packed_entry=True, stack_windows=stack)
                self.assertIn(".packed ", files["Certificate.lean"])
                self.assertEqual(".dupTop" in files["Certificate.lean"], stack)
                views.replay(files, "native")

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_stack_costs(self):
        from allowance_fixture import encode, word
        from test_fixed_move_layout import catalogue
        opts = catalogue(256, unlimited=False)
        del opts["sends"]
        del opts["methods"]["mint"]
        with sandbox() as (rpc, _, _):
            owner, agent = rpc.call("eth_accounts")[:2]

            def receipts(stack):
                image = compile_runtime(**opts, guarded=False, expected_calls=100, compact_indexed=True,
                                        compact_debits=True, early_topic=True, compact_pairs=True,
                                        size_keys=True, fuse_widths=True, packed_entry=True, stack_windows=stack)
                send = {"from": owner, "gas": hex(2_000_000)}
                init = constructor.creation(image.code, [], [])
                dep = rpc.send(dict(send, data="0x"+init.hex()))
                at = dep["contractAddress"]
                rpc.call("anvil_setStorageAt", at, "0x"+word(256+int(owner, 16)), "0x"+word(20))
                costs = [int(dep["gasUsed"], 16)]
                for method, sender, args, expected in (
                        ("balanceOf", owner, [owner], 20),
                        ("balanceOf", owner, [2**160], None),
                        ("approve", owner, [agent, 3], 1),
                        ("allowance", owner, [owner, agent], 3),
                        ("transferFrom", agent, [owner, agent, 4], None),
                        ("transferFrom", agent, [owner, agent, 3], 1),
                        ("send", agent, [agent, 2], 1),
                        ("balanceOf", agent, [agent], 3)):
                    tx = dict(send, to=at, data=f"0x{opts['methods'][method][0]:08x}" + encode(args))
                    tx["from"] = sender
                    result = (False, "0x") if expected is None else (True, "0x"+word(expected))
                    self.assertEqual(rpc.query(tx), result)
                    receipt = rpc.send(tx)
                    self.assertEqual(receipt["status"], hex(int(result[0])))
                    costs.append(int(receipt["gasUsed"], 16))
                return costs

            old, new = receipts(False), receipts(True)
            self.assertLess(new[0], old[0])
            # A dirty address reverts after an extra DUP1. Price it separately.
            self.assertEqual([b-a for a, b in zip(old[1:], new[1:], strict=True)],
                             [-3, 3, -14, 0, -1, -2, -1, -3])

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_misses(self):
        out = table()
        with sandbox() as (rpc, _, _):
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            create = "0x" + constructor.creation(out.code, [], []).hex()
            base["to"] = rpc.send(dict(base, data=create))["contractAddress"]
            measured = set()
            for tag in range(0x20, 0x20 + out.mode):
                receipt = rpc.send(dict(base, data=f"0x{tag:08x}"))
                self.assertEqual(receipt["status"], "0x0")
                # Exclude intrinsic and the common JUMPDEST PUSH0 PUSH0 REVERT.
                gas = int(receipt["gasUsed"], 16) - 21028 - 5
                weights = dict.fromkeys(TAGS, 0) | {tag: 1}
                self.assertEqual(gas, fixed_dispatch.routing(TAGS, out.mode, out.encoding, weights, arms=out.arms))
                measured.add(gas)
            self.assertEqual(measured, {47, 72})
            self.assertEqual(max(measured), fixed_dispatch.worst(TAGS, out.mode, out.encoding, arms=out.arms))
            for data, value, status in (("0x", 0, "0x0"), ("0x000000", 0, "0x0"),
                                        ("0x00000001", 1, "0x0"), ("0x00000001", 0, "0x1")):
                self.assertEqual(rpc.send(dict(base, data=data, value=hex(value)))["status"], status)


if __name__ == "__main__":
    unittest.main()
