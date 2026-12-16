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
                self.assertEqual(after.count("(.branch "), 1)
                self.assertLess(after.index(".mload "), after.index("(.branch "))
                self.assertLess(after.index("(.branch "), after.index("(.calc "))
                self.assertEqual(re.findall(r"\.calc \.(\w+) ", after),
                                 [op for op, _, _ in row["after"][1:]])
                self.assertIn(".reply", after)
            # Match Remote.arithmeticMul in DSL push order, including literals.
            self.assertIn(bytes.fromhex("6103e5600435818102"), image.code)
            rows[0]["after"][1][1] = ["lit", 998]
            with self.assertRaisesRegex(ValueError, "runtime.hex differs"):
                build(rows, match_code=image.code)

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
                             (["arg", 0], "6004355f5260205ff3"), (["caller", 0], "335f5260205ff3")):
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
                    dict(row, before=[["mul", ["arg", 0], ["lit", 1]]]),
                    dict(row, after=[["mul", ["temp", 0], ["temp", 1]]]),
                    dict(row, result=["temp", 6]), dict(row, result=["lit", 2**256]),
                    dict(row, result=["arg", 1]), dict(row, result=["slot", -1])):
            with self.subTest(plan=bad), self.assertRaises(ValueError):
                fixed_remote.Read.parse(bad)


if __name__ == "__main__":
    unittest.main()
