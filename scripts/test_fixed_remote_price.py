"""Checked word views can operate on a strict remote response and local inputs."""
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from backend import fixed_remote, fixed_update_image, fixed_updates, lift_remote


def prices(*, argument=False):
    """V1Math exactIn and exactOut, with a stored or supplied input reserve."""
    arg, x, y = ["arg", 0], ["arg" if argument else "slot", 1], ["temp", 0]
    zero, one, fee, scale = (["lit", n] for n in (0, 1, 997, 1000))
    a, b, c, d, e, f = (["temp", n] for n in range(1, 7))
    inputs = 2 if argument else 1
    common = dict(target=0, tag=0x70a08231, args=["self"], output=None, inputs=inputs,
                  types=["uint256"] * inputs, before=[["lt", zero, arg]])
    return [
        dict(common, name="getEthToTokenInputPrice",
             after=[["lt", zero, y], ["mul", fee, arg], ["mul", a, y], ["mul", scale, x],
                    ["add", c, a], ["div", b, d]], result=e),
        dict(common, name="getEthToTokenOutputPrice",
             after=[["lt", arg, y], ["mul", scale, x], ["mul", a, arg], ["sub", y, arg],
                    ["mul", fee, c], ["div", b, d], ["add", e, one]], result=f),
    ]


def build(rows, **kwargs):
    tags = (0xcd7724c3, 0x59e94862) if rows[0]["inputs"] == 1 else (0x11223344, 0x22334455)
    methods = {r["name"]: (tag, r["inputs"], True) for r, tag in zip(rows, tags, strict=True)}
    return fixed_update_image.compile_runtime(fixed_updates.Updates([]), methods=methods,
                                              remotes=rows, **kwargs)


class RemotePrice(unittest.TestCase):
    def test_checked_price_paths(self):
        for arg in (False, True):
            rows = prices(argument=arg)
            image = build(rows)
            self.assertEqual(build(rows, match_code=image.code).code, image.code)
            for row, pc in zip(rows, image.body_pc, strict=True):
                hint = lift_remote.trace(image.code, pc, arithmetic=True)
                before, after = hint.split("(.direct ")
                self.assertEqual(before.count("(.branch "), 1)
                self.assertEqual(after.count("(.branch "), 2)
                self.assertLess(after.index(".mload "), after.index("(.branch "))
                self.assertLess(after.index("(.branch "), after.index("(.calc "))
                # The second product uses a guarded nonzero right factor.
                # Recognise its inner DIV as part of the overflow check.
                scale = ("(.mul (.op (.swap 2) (.op (.dup 3) (.op (.next "
                         "(.binary .div)) (.op .xor ")
                self.assertEqual(after.count(scale), 1)
                after = after.replace(scale, "(.calc .mul ")
                self.assertEqual(re.findall(r"\.(?:calc|binary) \.(add|sub|div|mul)\b", after),
                                 [op for op, _, _ in row["after"][1:]])
                self.assertIn(".reply", after)
            # Match Remote.arithmeticMul in DSL push order, including literals.
            self.assertIn(bytes.fromhex("6103e582818102"), image.code)
            rows[0]["after"][1][1] = ["lit", 998]
            with self.assertRaisesRegex(ValueError, "runtime.hex differs"):
                build(rows, match_code=image.code)

    def test_product_needs_a_nonzero_right_factor(self):
        row = prices()[0]
        def product():
            _, _, _, reply = fixed_remote._layout(fixed_remote.Read.parse(row))
            return [block for block in reply if " MUL " in block][1]
        self.assertIn("DIV XOR", product())
        # Guarding an argument does not make a remote response nonzero.
        row["after"][0][2] = ["arg", 0]
        self.assertNotIn("DIV XOR", product())
        row["after"][0] = ["le", ["lit", 0], ["temp", 0]]
        self.assertNotIn("DIV XOR", product())
        row = prices()[1]
        self.assertIn("DIV XOR", product())
        row["before"] = []
        self.assertNotIn("DIV XOR", product())

    def test_increment_after_scaled_division(self):
        rows = prices()
        row = rows[1]
        x, y, d = ["slot", 1], ["temp", 0], ["temp", 1]
        q = ["temp", 2]
        row["result"] = ["temp", 3]
        def trace(scale, term, increment):
            row["after"] = [["mul", y, ["lit", scale]], ["div", x, d],
                            ["add", term, ["lit", increment]]]
            image = build(rows)
            return lift_remote.trace(image.code, image.body_pc[1], arithmetic=True)

        # y can be zero. The DIV guard must survive even when ADD is safe.
        hint = trace(2, q, 1)
        self.assertIn(".calc .div ", hint)
        self.assertIn("(.binary .add)", hint)
        for args in ((1, q, 1), (0, q, 1), (2, x, 1), (2, q, 2)):
            with self.subTest(args=args):
                self.assertIn(".calc .add ", trace(*args))

    def test_guards_must_dominate_the_exact_difference(self):
        rows = prices()
        def replay():
            image = build(rows)
            return lift_remote.trace(image.code, image.body_pc[1], arithmetic=True)
        after = rows[1]["after"]
        # Checked subtraction and division may both be elided under arg < y.
        hint = replay()
        self.assertIn("(.binary .sub)", hint)
        self.assertIn("(.binary .div)", hint)
        for guard in (["le", ["arg", 0], ["temp", 0]],
                      ["lt", ["temp", 0], ["arg", 0]],
                      ["lt", ["arg", 0], ["slot", 1]]):
            with self.subTest(guard=guard):
                after[0] = guard
                hint = replay()
                self.assertIn(".calc .sub ", hint)
                self.assertIn(".calc .div ", hint)
        # Even after a strict comparison, multiplication by zero can
        # invalidate the fact that the divisor is positive.
        after[0] = ["lt", ["arg", 0], ["temp", 0]]
        after[4][1] = ["lit", 0]
        hint = replay()
        self.assertIn("(.binary .sub)", hint)
        self.assertIn(".calc .div ", hint)

    def test_load_once_at_first_use(self):
        rows = prices()
        x, a, t = ["slot", 1], ["arg", 0], ["temp", 0]
        # Make the reserve checks explicit and put the reserve on the
        # left of products. Neither load is hoisted past a refusal.
        for row in rows:
            row["after"].insert(0, ["lt", ["lit", 0], x])
        rows[1]["after"][2:4] = [["mul", x, a], ["mul", ["temp", 1], ["lit", 1000]]]
        rows[1]["after"][5] = ["mul", ["temp", 3], ["lit", 997]]
        image = build(rows)
        for pc in image.body_pc:
            hint = lift_remote.trace(image.code, pc, arithmetic=True)
            before, after = hint.split("(.direct ")
            self.assertEqual(before.count(".next .input"), 1)
            self.assertNotIn(".next .input", after)
            self.assertEqual(before.count(".next .load"), 1)  # target
            self.assertEqual(after.count(".next .load"), 1)  # reserve
        # With the reserve first used after the remote check, its cache
        # entry must start after that check. No load on an earlier revert.
        rows[0]["after"][:2] = [["lt", ["lit", 0], t], ["lt", ["lit", 0], x]]
        image = build(rows)
        after = lift_remote.trace(image.code, image.body_pc[0], arithmetic=True).split("(.direct ")[1]
        self.assertLess(after.index("(.branch "), after.index(".next .load"))

    def test_same_input_in_guard_request_and_reply(self):
        rows = prices()
        rows[0]["args"] = ["arg0", "arg0"]
        image = build(rows)
        hint = lift_remote.trace(image.code, image.body_pc[0], arithmetic=True)
        self.assertEqual(hint.count(".next .input"), 1)
        self.assertIn("(.word 2 ", hint)
        self.assertIn("(.direct ", hint)
        self.assertIn(".reply", hint)

    def test_dup_window_falls_back_to_reloads(self):
        # The remote word is the deepest possible second operand. A cached
        # input or slot below a live word can cost an extra stack position.
        row, other = prices()
        x, t, one = ["slot", 1], ["temp", 0], ["lit", 1]
        row["after"] = [["lt", ["lit", 0], x]] + [["add", x, one]] * 14 + [["sub", t, x]]
        row["result"] = ["temp", 15]
        image = build([other, row])
        hint = lift_remote.trace(image.code, image.body_pc[1], arithmetic=True)
        self.assertIn("(.dup 16)", hint)
        self.assertEqual(hint.count(".next .load"), 17)
        self.assertIn(".reply", hint)

    def test_last_use_keeps_operand_order(self):
        row = prices()[0]
        x, t, k = ["slot", 1], ["temp", 0], ["lit", 123]
        # Do not commute an addition to consume its second push operand.
        row.update(before=[], after=[["add", t, x], ["mul", ["temp", 1], k]],
                   result=["temp", 2])
        _, _, _, reply = fixed_remote._layout(fixed_remote.Read.parse(row))
        self.assertTrue(reply[1].startswith("1 SLOAD DUP2 "))
        self.assertTrue(reply[2].startswith("123 DUP2 DUP2 DUP2 MUL SWAP2 DUP3 DIV XOR "))
        self.assertEqual(reply[3:], ["0 STORE"])
        row["result"] = ["temp", 1]
        _, _, _, reply = fixed_remote._layout(fixed_remote.Read.parse(row))
        self.assertTrue(reply[2].startswith("123 DUP2 DUP2 DUP2 MUL SWAP2 DUP3 DIV XOR "))
        self.assertEqual(reply[3:], ["DUP2", "0 STORE"])
        # A zero factor cannot be used to detect overflow by division.
        row["after"][1][2] = ["lit", 0]
        _, _, _, reply = fixed_remote._layout(fixed_remote.Read.parse(row))
        self.assertTrue(reply[2].startswith("DUP1 0 DUP2 DUP2 MUL "))
        self.assertNotIn("DIV XOR", reply[2])

    def test_plain_read_bytes(self):
        rows = [{k: v for k, v in row.items() if k not in ("before", "after", "result")}
                for row in prices()]
        original = build(rows).code
        explicit = [dict(rows[0], before=[], after=[], result=["temp", 0]),
                    dict(rows[1], result=["temp", 0])]
        self.assertEqual(build(explicit).code, original)

    def test_return_sources(self):
        rows = prices()
        for result, tail in ((["temp", 0], "60205ff3"), (["temp", 1], "845f5260205ff3"),
                             (["arg", 0], "865f5260205ff3"), (["caller", 0], "335f5260205ff3")):
            with self.subTest(result=result):
                image = build([dict(rows[0], result=result), rows[1]])
                hint = lift_remote.trace(image.code, image.body_pc[0], arithmetic=True)
                self.assertIn(".reply", hint)
                self.assertIn(bytes.fromhex(tail), image.code[:image.body_pc[1]])

    def test_before_only_and_after_only(self):
        rows = prices()
        del rows[0]["before"]
        del rows[1]["after"]
        rows[1]["result"] = ["temp", 0]
        image = build(rows)
        hints = [lift_remote.trace(image.code, pc, arithmetic=True) for pc in image.body_pc]
        self.assertLess(hints[0].index(".direct "), hints[0].index(".branch "))
        self.assertLess(hints[1].index(".branch "), hints[1].index(".direct "))
        self.assertNotIn(".mload ", hints[1])

    def test_bad_remote_plans(self):
        row = prices()[0]
        missing = {k: v for k, v in row.items() if k not in ("before", "after", "result")}
        for bad in (dict(missing, before=[]), dict(missing, after=[]), dict(row, result=None),
                    dict(row, output=0), dict(row, before=[["lt", ["lit", 0], ["temp", 0]]]),
                    dict(row, before=[["mul", ["temp", 0], ["lit", 1]]]),
                    dict(row, after=[["mul", ["temp", 0], ["temp", 1]]]),
                    dict(row, result=["temp", 6]), dict(row, result=["lit", 2**256]),
                    dict(row, result=["arg", 1]), dict(row, result=["slot", -1])):
            with self.subTest(plan=bad), self.assertRaises(ValueError):
                fixed_remote.Read.parse(bad)

    def test_first_request_uses_computed_argument(self):
        row, other = prices()
        row.update(before=[["mul", ["arg", 0], ["lit", 2]]], args=["temp0"],
                   after=[["sub", ["temp", 1], ["temp", 0]]], result=["temp", 2])
        out = build([row, other])
        hint = lift_remote.trace(out.code, out.body_pc[0], arithmetic=True)
        prefix, end = hint.split("(.direct ")
        self.assertIn(".mul ", prefix)
        self.assertIn("(.word 1 ", prefix)
        self.assertIn(".calc .sub ", end)
        self.assertIn(".reply", end)

    def test_read_series_reuses_answers_not_scratch(self):
        row, other = prices()
        # A short first request does not mean that MSIZE stays 32.
        step = dict(target=1, tag=0xabc, args=["temp1", "temp0", "arg0"],
                    before=[["sub", ["temp", 0], ["arg", 0]]])
        last = dict(target=1, tag=0xdef, args=[], before=[])
        row.update(args=[], following=[step, last], after=[], result=["temp", 0])
        out = build([row, other])
        hint = lift_remote.trace(out.code, out.body_pc[0], arithmetic=True)
        first, second, third, end = hint.split("(.direct ")
        self.assertIn("(.msize ", first)
        self.assertIn(".calc .sub ", second)
        for i in range(1, 4):
            self.assertIn(f"(.word {i} ", second)
        self.assertNotIn(".msize ", second + third + end)
        self.assertIn("(.word 0 ", end)
        self.assertIn(".reply", end)
        self.assertEqual((first + second + third + end).count(".mload "), 1)
        # The two unused replies are still required to be well formed.
        row.update(result=["temp", 3])
        out = build([row, other])
        hint = lift_remote.trace(out.code, out.body_pc[0], arithmetic=True)
        self.assertEqual(hint.count("(.direct "), 3)
        self.assertNotIn("(.word ", hint.split("(.direct ")[-1])

    def test_immutable_abi_words_survive_shorter_and_empty_requests(self):
        row, other = prices()
        args = [["self", "arg0", "sender"], ["temp0", "arg0"], [],
                ["temp0", "self", "sender"], ["self", "arg0", "sender"]]
        row.update(args=args[0], following=[dict(target=i, tag=i + 4, args=a, before=[])
                                            for i, a in enumerate(args[1:])],
                   after=[], result=["temp", 4])
        read = fixed_remote.Read.parse(row)
        self.assertEqual(list(fixed_remote._argument_writes(read, True)),
                         [tuple(args[0]), ("temp0", None), (), (None, "self", None),
                          ("self", "arg0", None)])
        from unittest.mock import patch
        original = fixed_remote._argument_writes
        with patch.object(fixed_remote, "_argument_writes", lambda r, _: original(r, False)):
            old = build([row, other])
        out = build([row, other])
        self.assertLess(len(out.code), len(old.code))
        self.assertEqual(old, build([row, other], match_code=old.code))
        hint = lift_remote.trace(out.code, out.body_pc[0], arithmetic=True)
        chunks = hint.split("(.direct ")
        self.assertEqual(len(chunks), 6)
        self.assertEqual([[k for k in range(1, 4) if f"(.word {k} " in piece] for piece in chunks],
                         [[1, 2, 3], [1], [], [2], [1, 2], []])

    def test_no_fact_transfer_between_replies_or_slot_reloads(self):
        row, other = prices()
        divisor = ["slot", 1]
        step = dict(target=0, tag=row["tag"], args=row["args"],
                    before=[["lt", ["lit", 0], divisor], ["lt", ["lit", 0], ["temp", 0]]])
        for src, guarded in ((["temp", 0], True), (["temp", 1], False), (divisor, False)):
            row.update(following=[step], after=[["div", ["arg", 0], src]], result=["temp", 2])
            out = build([row, other])
            hint = lift_remote.trace(out.code, out.body_pc[0], arithmetic=True)
            end = hint.split("(.direct ")[-1]
            self.assertIn("(.binary .div)" if guarded else ".calc .div ", end)
            if src == divisor:
                self.assertIn(".next .load", end)

    def test_read_series_plan_projection(self):
        row = prices()[0]
        step = dict(target=1, tag=2, method="quote", args=["temp0", "arg0", "self"], before=[])
        row.update(method="balanceOf", following=[step], after=[], result=["temp", 1])
        a, b = fixed_remote.steps([row])
        self.assertEqual(fixed_remote.argument_types(a), ("address",))
        self.assertEqual(fixed_remote.argument_types(b), ("uint256", "uint256", "address"))
        plan, = fixed_remote.plans([row])
        fixed_remote.Read.parse(plan)
        self.assertNotIn("method", plan)
        self.assertNotIn("method", plan["following"][0])
        self.assertEqual(row["following"][0]["method"], "quote")

    def test_reject_bad_later_read(self):
        row = prices()[0]
        step = dict(target=1, tag=0xabc, args=["temp0"], before=[])
        row.update(after=[], result=["temp", 0])
        for bad in (dict(step, args=["temp1"]), dict(step, args=["temp00"]),
                    dict(step, args=["arg1"]), dict(step, target=-1), dict(step, tag=2**32),
                    dict(step, before=[["lt", ["lit", 0], ["temp", 1]]]),
                    dict(step, output=1), dict(step, before=None), None):
            with self.subTest(step=bad), self.assertRaises(ValueError):
                fixed_remote.Read.parse(dict(row, following=[bad]))
        for bad in (dict(row, following=None), dict(row, args=["temp0"]),
                    dict(row, output=0, following=[step])):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                fixed_remote.Read.parse(bad)

    def test_join_series_on_destination_slots_only(self):
        def pair(first, last, name):
            row = prices()[0]
            return dict(row, target=first, name=name, result=["temp", 2],
                        following=[dict(target=last, tag=row["tag"], args=["self"], before=[])],
                        after=[["sub", ["temp", 0], ["temp", 1]]])

        for targets in ((1, 0), (42, 42), (0, 1), (0, 2)):
            rows = [pair(0, 1, "forward"), pair(*targets, "reverse")]
            short = build(rows)
            hot = build(rows, expected_calls=100000)
            self.assertLess(len(short.code), len(hot.code))
            for out in short, hot:
                self.assertEqual(build(rows, match_code=out.code).code, out.code)
                for index, pc in enumerate(out.body_pc):
                    hint = lift_remote.trace(out.code, pc, arithmetic=True)
                    self.assertEqual(hint.count("(.direct "), 2)
                    self.assertEqual(hint.count("(.go "), int(out is short and index == 0))
                    self.assertIn("(.calc .sub ", hint)

        a, b = pair(0, 1, "left"), pair(1, 0, "right")
        for diff in (dict(after=[["add", ["temp", 0], ["temp", 1]]]),
                     dict(result=["temp", 0]), dict(tag=a["tag"] + 1),
                     dict(before=[["lt", ["lit", 1], ["arg", 0]]]),
                     dict(following=[dict(b["following"][0], args=["sender"])])):
            with self.subTest(diff=diff):
                self.assertFalse(fixed_remote.join_savings(
                    [fixed_remote.Read.parse(a), fixed_remote.Read.parse(b | diff)]))


if __name__ == "__main__":
    unittest.main()
