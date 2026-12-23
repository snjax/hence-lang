#!/usr/bin/env python3
"""A certificate may use an answer of Z3 only if Z3 gave it in the same run.

Such an answer is an axiom of the certificate, so its name must not be enough. The test takes the
certificate of a real package and adds a second theorem with the same statement, proved by an axiom
that somebody wrote down. The report command must accept the first and refuse the second.
The engine has to be compiled before (see scripts/core.py)."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import core
from backend.core import codegen, stock

SOURCE = core.ROOT / "tests/core/small/RaiseTotal.hence"
FORGED = "axiom {name} : type_of% @verified\ntheorem forged : type_of% @verified := {name}\ncore_report forged\nend Certificate\n"


class Trust(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = json.loads(core.specification(SOURCE))
        out = codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False))
        cls.text = core.certificate(core.Part("", core.joined(SOURCE), out.creation, out.runtime, out.hints), [], core.BLOCK, False)

    def lean(self, text):
        """The reports and the errors of a certificate."""
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Certificate.lean"
            path.write_text(text)
            out, err, _ = core.lean("--json", path)
        said = [json.loads(x) for x in out.splitlines()]
        reports = [json.loads(m["data"].removeprefix("hence-report ")) for m in said if m["data"].startswith("hence-report ")]
        return reports, [m["data"] for m in said if m["severity"] == "error"], err

    def test_forged_answer(self):
        self.assertIsNone(core.unsolved())
        for name in "_z3.q1_1", "Hence.Core._z3.q1_1", "verified._z3.q12345_67890":
            with self.subTest(name):
                reports, errors, err = self.lean(self.text.replace("end Certificate\n", FORGED.format(name=name)))
                self.assertEqual([r["theorem"] for r in reports], ["Certificate.verified"], errors or err)
                self.assertEqual(errors, [f"Certificate.forged assumes Certificate.{name}"])
        # The honest theorem names what Z3 has answered, and nothing else counts as logic.
        self.assertTrue(reports[0]["solvers"])
        self.assertLessEqual(set(reports[0]["axioms"]), {"propext", "Classical.choice", "Quot.sound"})


if __name__ == "__main__":
    unittest.main()
