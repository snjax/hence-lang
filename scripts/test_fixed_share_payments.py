"""Independent price and replay checks for strict payments of different widths."""
import unittest

import fixed_views
from backend import fixed_sends, fixed_update_image, fixed_updates, lift_remote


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
