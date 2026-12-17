"""Independent pricing and replay checks for shared external calls."""
import unittest

import fixed_views
from backend import fixed_dispatch, fixed_formula, fixed_sends, fixed_update_image, fixed_updates, lift_remote


def batch(width_sets):
    rows = []
    for i, widths in enumerate(width_sets):
        read = dict(target=0, tag=0xe1e2e3e4, args=[])
        calls = [dict(target=n, tag=0xabc12340+n, args=["sender", "temp0", "self"][:n]) for n in widths]
        rows.append(dict(read, name=f"move{i}", types=[], writes=[], reads=[0], following=calls))
    return rows


def image(rows, **kw):
    methods = {r["name"]: (0xb3d55660+i, 0, False) for i, r in enumerate(rows)}
    return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods, sends=rows, **kw)


def repeated_reads(count, *, guard=False):
    def read(n):
        return dict(target=n, tag=0x12345678, args=["self"])

    def payment(n):
        return dict(target=n, tag=0xabc12340+n, args=["sender"])

    rows = []
    for i in range(3):
        steps = [read(k) for k in range(1, count)]
        steps.extend(payment(k) for k in range(count))
        # Different external selectors keep these methods independent.
        steps.append(payment(i+4))
        if guard:
            steps[count-1]["before"] = [["lt", ["lit", j], ["temp", j]] for j in range(count)]
        rows.append(dict(read(0), name=f"take{i}", types=[], writes=[], reads=list(range(count)), following=steps))
    return rows


class TestReadRuns(unittest.TestCase):
    def test_linked_read_entry_break_even(self):
        # The longer arm is the hottest. Placing the shared read there
        # widens a jump and costs 204 extra gas at deployment. Avoiding
        # PUSH + JUMP saves 11 * (6 - 4) / 10 gas per expected call.
        rows = repeated_reads(2, guard=True)
        rows[1]["following"] += rows[1]["following"][-1:] * 3
        options = dict(share_reads=True, place_methods=True, borrow_targets=True,
                       call_weights={"take1": 6, "take2": 4})
        small = image(rows, expected_calls=92, **options)
        hot = image(rows, expected_calls=93, **options)
        self.assertEqual(len(hot.code), len(small.code) + 1)
        self.assertEqual(fixed_dispatch.deployment(hot.code, None) -
                         fixed_dispatch.deployment(small.code, None), 204)
        for out in (small, hot):
            self.assertEqual(image(rows, match_code=out.code), out)
            for pc, count in zip(out.body_pc, (3, 6, 3), strict=True):
                trace = lift_remote.trace(out.code, pc, effects=True, mixed=True, arithmetic=True)
                self.assertEqual(trace.count("(.direct "), 2)
                self.assertEqual(trace.count(".move "), count)

    def test_formula_last_use(self):
        # The third word (temp2) serves as the continuation. Preserve it
        # even where repeated bindings would otherwise be consumed.
        t = lambda n: ["temp", n]
        ops = [["add", t(0), t(1)], ["add", t(3), t(0)], ["add", t(3), t(4)],
               ["div", t(3), t(5)]]
        plain, old = fixed_formula._schedule(ops, 3, set(), retire=False)
        fast, retired = fixed_formula._schedule(ops, 3, set(), keep=3)
        self.assertFalse(old)
        self.assertEqual(retired, {4, 5})
        self.assertEqual(fast[:2], plain[:2])
        self.assertTrue(fast[2].startswith("DUP2 DUP2 ADD"), fast)
        self.assertTrue(fast[3].startswith("DUP2 "), fast)
        self.assertEqual(fixed_updates.local_cost(" ".join(plain))[0] -
                         fixed_updates.local_cost(" ".join(fast))[0], 6)
        self.assertEqual(fixed_formula._schedule(ops, 3, set(), keep=3, live={5})[1], {4})
        with self.assertRaisesRegex(ValueError, "boolean"):
            image(repeated_reads(2), retire_formula=1)

    def test_multiple_sites(self):
        for n, guard in ((2, False), (3, True)):
            rows = repeated_reads(n, guard=guard)
            plain = image(rows, expected_calls=10)
            options = dict(share_reads=True, expected_calls=10)
            shared = image(rows, **options)
            shifted = image(rows, call_weights={"take2": 10}, **options)
            self.assertLess(len(shared.code), len(plain.code))
            self.assertLess(len(shifted.code), len(plain.code))
            self.assertEqual(image(rows, expected_calls=100000, share_reads=True), image(rows, expected_calls=100000))
            for out in (plain, shared, shifted):
                self.assertEqual(image(rows, match_code=out.code), out)
                for pc in out.body_pc:
                    trace = lift_remote.trace(out.code, pc, effects=True, mixed=True, arithmetic=True)
                    self.assertEqual(trace.count("(.direct "), n)
                    self.assertEqual(trace.count(".move "), n+1)
            # Corrupt a literal return destination after the acquire.
            code = bytearray(shared.code)
            pc = shared.body_pc[1] + 4
            self.assertIn(code[pc], (0x60, 0x61))
            code[pc+1] ^= 1
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                image(rows, match_code=bytes(code))

    def test_borrow_cached_targets(self):
        # Link a shared read with and without outlining identical runs.
        # Its return PC sits between the address and the call arguments.
        for n, outline in ((2, False), (3, True)):
            rows = repeated_reads(n, guard=outline)
            options = dict(expected_calls=10, share_reads=outline)
            old = image(rows, **options)
            selected = image(rows, **options, borrow_targets=True)
            self.assertLess(len(selected.code), len(old.code))
            self.assertEqual(image(rows, match_code=selected.code), selected)
            for pc in selected.body_pc:
                trace = lift_remote.trace(selected.code, pc, effects=True, mixed=True, arithmetic=True)
                self.assertEqual(trace.count("(.direct "), n)
                self.assertEqual(trace.count(".move "), n+1)
            bad = selected.code.replace(bytes.fromhex("855afa"), bytes.fromhex("845afa"), 1)
            self.assertNotEqual(selected.code, bad)
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                image(rows, match_code=bad)
        with self.assertRaisesRegex(ValueError, "boolean"):
            image(rows, borrow_targets=1)

    def test_different_slots(self):
        rows = repeated_reads(2)
        rows[2]["target"] = 9
        rows[2]["following"][1]["target"] = 9
        self.assertEqual(image(rows, expected_calls=0, share_reads=True), image(rows, expected_calls=0))
        with self.assertRaisesRegex(ValueError, "boolean"):
            image(rows, share_reads=1)


class TestSharePayments(unittest.TestCase):
    def test_weighted(self):
        rows = batch([[1, 1, 2], [2, 2, 3, 3], [1, 1, 2]])
        calls = tuple(map(fixed_sends.Send.parse, rows))
        windows, old = fixed_sends.call_windows(calls)
        for weights, winner in ((None, 1), ({"move1": 100}, 2)):
            plan, cost = fixed_sends.share_payments(calls, windows, old, weights)
            self.assertEqual({w.common for w in plan.values()}, {winner})
            for row in rows:
                expected = sum(1 if len(s["args"]) == winner else 12 for s in row["following"])
                self.assertEqual(old[row["name"]] - cost[row["name"]], expected)

    def test_merged_and_legacy(self):
        rows = batch([[1, 1, 2, 2], [2, 2, 1, 1]])
        old = image(rows, expected_calls=0)
        shared = image(rows, share_payments=True, expected_calls=0)
        hot = image(rows, share_payments=True, expected_calls=100000)
        self.assertLess(len(shared.code), len(old.code))
        self.assertEqual(shared.code.count(b"\x5a\xf1"), 1)
        self.assertGreater(hot.code.count(b"\x5a\xf1"), 1)
        for out in (old, shared, hot):
            self.assertEqual(image(rows, match_code=out.code), out)
            for pc in out.body_pc:
                trace = lift_remote.trace(out.code, pc, effects=True, mixed=True)
                self.assertEqual(trace.count(".move .direct "), 4)
        changed = shared.code.replace(b"\x5a\xf1", b"\x5a\xfa")
        with self.assertRaisesRegex(ValueError, "differs from local compilation"):
            image(rows, match_code=changed)

    def test_one_width(self):
        rows = batch([[2, 2]])
        self.assertEqual(image(rows), image(rows, share_payments=True))
        with self.assertRaisesRegex(ValueError, "boolean"):
            image(rows, share_payments=1)


if __name__ == "__main__":
    unittest.main()
