#!/usr/bin/env python3
"""What a certificate must not take over from a package or from somebody else's Lean code.

It may use an answer of Z3 or a result of compiled code only if it was found in the same run.

Both are axioms of the certificate, so a name must not be enough. The test takes the certificate of a
real package and adds a second theorem with the same statement, proved by an axiom that somebody wrote
down. The report command must accept the first and refuse the second.

The hints of a package say where each table is stored. A table without a place of its own would be missing
in the statement, so such hints are refused, whatever the code does. The same holds for each word of a string.
scripts/test_core_computed.py is about the exception, a field that an invariant determines.
The engine has to be compiled before (see scripts/core.py)."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
import unittest.mock

import core
sys.path.append(str(core.ROOT / "untrusted"))
from backend.core import codegen, stock
from backend.core.evm import disassemble
from core_report import entry, report

SOURCE = core.ROOT / "tests/core/small/RaiseTotal.hence"
TEXTS = core.ROOT / "tests/core/small/Caption.hence"
UNPLACED = "layout: the storage layout keeps all entries apart and has a place for every table that no invariant determines"
FORGED = "axiom {name} : type_of% @verified\ntheorem forged : type_of% @verified := {name}\ncore_report forged\nend Certificate\n"


class Trust(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = json.loads(core.specification(SOURCE))
        cls.out = codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False))
        cls.text = cls.certificate(cls.out.hints)

    @classmethod
    def certificate(cls, hints, source=SOURCE, out=None):
        out = out or cls.out
        return core.certificate(core.Part("", core.joined(source), out.creation, out.runtime, hints), [], core.BLOCK, False)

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
        for name in "_z3.q1_1", "Hence.Core._z3.q1_1", "verified._z3.q12345_67890", "x._native.native_decide.ax_1":
            with self.subTest(name):
                reports, errors, err = self.lean(self.text.replace("end Certificate\n", FORGED.format(name=name)))
                self.assertEqual([r["theorem"] for r in reports], ["Certificate.verified"], errors or err)
                self.assertEqual(errors, [f"Certificate.forged assumes Certificate.{name}"])
        self.assertTrue(reports[0]["native"])
        # The example of a creation has a theorem of its own, which the report repeats.
        self.assertTrue([x for x in reports[0]["native"] if x.startswith("Certificate.verified.example.")], reports[0]["native"])
        # The honest theorem names what Z3 has answered, and nothing else counts as logic.
        self.assertTrue(reports[0]["solvers"])
        self.assertLessEqual(set(reports[0]["axioms"]), {"propext", "Classical.choice", "Quot.sound"})

    def test_shape_of_the_report(self):
        """Tests that play the driver make up a report. It must not lag behind the real one."""
        (core.ROOT / ".work").mkdir(exist_ok=True)
        with TemporaryDirectory(dir=core.ROOT / ".work") as tmp:
            real = core.build(core.ROOT / "tests/core/small/Stuck.hence", Path(tmp) / "package", core.BLOCK)
        made = report(b"", b"", b"", core.BLOCK, entry("constructor", 1), [entry("f()", 1)])
        self.assertEqual(real.keys(), made.keys())
        self.assertEqual(real["constructor"].keys(), made["constructor"].keys())
        self.assertEqual(real["methods"][0].keys(), made["methods"][0].keys())
        # A reader sees only the report, so it has to say what a missing example means.
        self.assertIn("no successful call of reset(). This does not say that there is none", real["uncalled"])

    def test_undeclared_answers(self):
        """A `false` that the interface doesn't declare goes unnoticed, so the report has to name such calls."""
        text = """interface Token { transfer(to: address, n: UInt)RESULT }
contract Sweep {
  endpoint Asset using Token
  external f(token: Asset, n: UInt) {
    LOOKED call token.transfer(caller, n)
    LOOKED call token.transfer(self, n)
  }
ABI}
"""
        def unseen(result, looked, abi=""):
            with TemporaryDirectory() as tmp:
                path = Path(tmp) / "Sweep.hence"
                path.write_text(text.replace("RESULT", result).replace("LOOKED", looked).replace("ABI", abi))
                return core.unseen(json.loads(core.specification(path)))
        row = dict(contract="Sweep", method="transfer(address,uint256)")
        self.assertEqual(unseen("", ""), [row | {"line": 5}, row | {"line": 6}])
        self.assertEqual(unseen(": bool", "require"), [])
        self.assertEqual(unseen(": bool", "require", "  abi { Token.transfer(address, uint256): bool? }\n"), [])
        # Whoever ignores an answer openly has seen it.
        self.assertEqual(unseen(": bool", "let _ ="), [])
        # The code of a certified contract is known, and so is what it answers.
        step = dict(op="call", line=3, trust=["certified", "Bell"], method=dict(signature="ring()", outputs=[]))
        self.assertEqual(core.unseen(dict(name="Tower", methods=[step])), [])
        self.assertEqual(core.unseen(dict(name="Tower", methods=[step | {"trust": ["abi"]}])), [dict(contract="Tower", method="ring()", line=3)])

    def test_false_result(self):
        """The form of a result of compiled code is not enough either. It has to be true. If nobody can evaluate it
        here, as with a definition that has no code, the error must not call it false."""
        lie = ("noncomputable def dark : Nat := 1\n"
               "axiom x._native.native_decide.ax_1 : (1 == {right} && true) = true\n"
               "theorem forged : type_of% @verified := have _ := x._native.native_decide.ax_1; verified\n"
               "core_report forged\nend Certificate\n")
        for right, said in (1, None), (2, "it evaluates to false:\n  1 == 2 && true"), ("dark", "it cannot be evaluated again"):
            with self.subTest(right):
                reports, errors, err = self.lean(self.text.replace("end Certificate\n", lie.format(right=right)))
                self.assertEqual(len(reports), 2 if said is None else 1, errors or err)
                self.assertEqual(len(errors), said is not None, errors)
                for e in errors:
                    self.assertTrue(e.startswith("Certificate.forged assumes Certificate.x._native.native_decide.ax_1. "), e)
                    self.assertIn(said, e)
                    self.assertEqual("dark" in e.split("The reason:")[-1], right == "dark", e)

    def outside(self, source, out, name):
        """Check both the package reader and the independent layout check in Lean."""
        places = out.hints["places"]
        other = places | {name: places[name] | {"entry": 99}}
        with self.assertRaisesRegex(ValueError, "refers to missing layout entry 99"):
            self.certificate(out.hints | {"places": other}, source, out)
        # The reader now stops before generating Lean. Change just this word in a
        # well-formed certificate to exercise the second check as well.
        original = self.certificate(out.hints, source, out)
        _, moved, _, _ = core.ways(out.hints["layout"], places)
        before = core.place(name, moved[name], moved)
        after = core.place(name, moved[name] | {"entry": 99}, moved)
        self.assertEqual(original.count(before), 1)
        reports, errors, err = self.lean(original.replace(before, after))
        self.assertEqual(reports, [], err)
        self.assertIn(UNPLACED, errors)

    def test_tables_without_a_place(self):
        places = self.out.hints["places"]
        first, second = list(places)[:2]
        lost = {k: v for k, v in places.items() if k != first}
        self.outside(SOURCE, self.out, first)
        for name, other in ("lost", lost), ("shared", places | {first: places[second]}):
            with self.subTest(name):
                reports, errors, err = self.lean(self.certificate(self.out.hints | {"places": other}))
                self.assertEqual(reports, [], err)
                self.assertIn(UNPLACED, errors)

    def test_parts_of_a_string_without_a_place(self):
        """Each word of a string needs a cell, and no two words the same one. The length alone says little."""
        out = codegen.compile(stock.lower(json.loads(core.specification(TEXTS)))[0], codegen.Options(packing=False))
        places = out.hints["places"]
        self.assertEqual(list(places), ["label.length", "label.0", "label.1"])
        cases = {"all": places}
        for name, other in zip(places, ("label.0", "label.1", "label.length")):
            cases[f"{name} lost"] = {k: v for k, v in places.items() if k != name}
            with self.subTest(f"{name} outside"):
                self.outside(TEXTS, out, name)
            cases[f"{name} shared"] = places | {name: places[other]}
        for name, other in cases.items():
            with self.subTest(name):
                reports, errors, err = self.lean(self.certificate(out.hints | {"places": other}, TEXTS, out))
                self.assertEqual(len(reports), name == "all", errors or err)
                # Without its first word this is no string any more, so the source has no field for the length.
                said = "layout: the storage has a place for label.length, and the source has no field like this" if name == "label.0 lost" else UNPLACED
                self.assertEqual(said in errors, name != "all", errors)

    def test_engine_older_than_its_sources(self):
        """The rules of an old engine are not those that the reader finds in the sources."""
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Old.lean").write_text("def old := 1\n")
            (root / "lakefile.toml").write_text('name = "old"\n[[lean_lib]]\nname = "Old"\n')
            (root / "lean-toolchain").write_text((core.ROOT / "lean-toolchain").read_text())
            with unittest.mock.patch.object(core, "ROOT", root):
                with self.assertRaisesRegex(SystemExit, "compile the engine first: lake build Old$"):
                    core.built("core", "Old")
                subprocess.run(["lake", "build", "Old"], cwd=root, check=True, capture_output=True)
                core.built("core", "Old")
                (root / "Old.lean").write_text("def old := 2\n")
                with self.assertRaisesRegex(SystemExit, "compile the engine first: lake build Old$"):
                    core.built("core", "Old")

    def test_clock_in_the_past(self):
        """A theorem for block times below 2^30 would be true and say nothing, since all blocks are later."""
        for bits, message in ("30", "from 32 on"), ("64", "no such file"):
            with self.subTest(bits):
                run = subprocess.run([sys.executable, "-B", core.ROOT / "scripts/core.py", "build", "absent.hence", "absent", "--clock", bits],
                                     capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0)
                self.assertIn(message, run.stderr)

    def test_instruction_outside_of_the_model(self):
        """The theorem would be empty for a run that leaves the model, so no reachable instruction may do that."""
        source = core.ROOT / "tests/core/small/OpenCounter.hence"
        out = codegen.compile(stock.lower(json.loads(core.specification(source)))[0], codegen.Options(packing=False))
        # The gas of the call becomes the number of the chain, which is enough for no call.
        at = next(pc for pc, name, _ in disassemble(out.runtime) if name == "gas")
        changed = out.runtime[:at] + b"\x46" + out.runtime[at+1:]
        for name, runtime in ("same", out.runtime), ("changed", changed):
            with self.subTest(name):
                part = core.Part("", core.joined(source), out.creation.replace(out.runtime, runtime), runtime, out.hints)
                reports, errors, err = self.lean(core.certificate(part, [], core.BLOCK, False))
                self.assertEqual(len(reports), name == "same", errors or err)
                self.assertEqual([e for e in errors if "unsupported" in e and f"pc {at}" in e] != [], name == "changed", errors)

    def test_hash_of_a_huge_range(self):
        """A wrong instruction can hash 2^200 bytes. Lean has to refuse that and not to run out of stack."""
        source = core.ROOT / "tests/core/small/NestedOffer.hence"
        out = codegen.compile(stock.lower(json.loads(core.specification(source)))[0], codegen.Options(packing=False))
        # A shift that makes a large constant becomes the hash of a range of that length.
        shifts = [pc for pc, name, _ in disassemble(out.runtime) if name == "shl"]
        self.assertTrue(shifts)
        for at in shifts:
            with self.subTest(at):
                runtime = out.runtime[:at] + b"\x20" + out.runtime[at+1:]
                part = core.Part("", core.joined(source), out.creation.replace(out.runtime, runtime), runtime, out.hints)
                reports, errors, err = self.lean(core.certificate(part, [], core.BLOCK, False))
                self.assertFalse(reports)
                self.assertTrue(errors, err)
                self.assertNotIn("overflow", err)


if __name__ == "__main__":
    unittest.main()
