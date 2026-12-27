"""The solver that Lean asks: the same query gets the same answer, and a wrong hint proves nothing.
Without the solver, Lean says so where a goal stays open.

    python3 -B scripts/test_core_solver.py

The engine has to be compiled before (see scripts/core.py)."""
import os
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
PYTHON = os.environ.get("HENCE_SOLVER_PYTHON") or sys.executable
if os.environ.get("HENCE_SOLVER_PYTHON") and Path(PYTHON).resolve() != Path(sys.executable).resolve():
    os.execv(PYTHON, [PYTHON, "-B", *sys.argv])
sys.path.insert(0, str(ROOT / "scripts"))
import z3

import core
import core_property
import core_solvers
import solver_server
import solver_unknowns

HARD = [line for line in (ROOT / "tests/core/queries.txt").read_text().splitlines() if not line.startswith("#")]
FEW = "(declare-const v0 Int)(assert (<= 0 v0))(declare-const v1 Int)(assert (<= 0 v1))"
EASY = [FEW + rest for rest in (
    "(assert (< (+ v0 v1) v0))", "(assert (= (* 3 v0) (+ (* 6 v1) 1)))", "(assert (= (* 3 v0) (+ (* 6 v1) 3)))",
    "(assert (= (ite (<= v0 5) 1 2) 2))", "(assert (<= v0 5))(assert (= (ite (<= v0 5) 1 2) 2))")]


def work(text):
    """The answer, and how much the solver did for it."""
    queries, start = [], solver_server.Query.__init__

    def keep(self, text):
        queries.append(self)
        start(self, text)

    with patch.object(solver_server.Query, "__init__", keep):
        said = solver_server.answer(text)
    return said, queries[0].asked, queries[0].searched


# No choice of these ten numbers has the sum 30000. Lean's own rules do not try all of them. The second goal is false.
GOALS = """import Hence.Core.Tactic
example (a b c d e f g h i j : Nat) (_ : a ≤ 1) (_ : b ≤ 1) (_ : c ≤ 1) (_ : d ≤ 1) (_ : e ≤ 1) (_ : f ≤ 1) (_ : g ≤ 1)
    (_ : h ≤ 1) (_ : i ≤ 1) (_ : j ≤ 1) :
  1235*a + 2347*b + 3469*c + 4583*d + 5693*e + 6803*f + 7919*g + 8537*h + 9649*i + 10753*j ≠ 30000 := by core_arith
example (x y : Nat) (_ : x ≤ y) : x < y := by core_arith
"""


class Missing(unittest.TestCase):
    def errors(self, python):
        """What Lean says about the two goals, and whether that names the variable for the solver."""
        # The programs do not start without the solver. This is what happens if it is lost later.
        with TemporaryDirectory() as tmp, patch.object(core_solvers, "find", return_value=python):
            path = Path(tmp) / "Goals.lean"
            path.write_text(GOALS)
            out, _, _ = core.lean(path)
        said = re.split(r"^\S+: error: core_arith: ", out, flags=re.M)[1:]
        return [(text.split(" (")[0].split(" for ")[0], f"`{python} scripts/solver_server.py`" in text and "HENCE_SOLVER_PYTHON" in text)
                for text in said]

    def test_missing_solver(self):
        self.assertEqual(self.errors(PYTHON), [("the condition is false", False)])
        self.assertEqual(self.errors("/nowhere/python"), [("no proof", True), ("the condition is false", False)])

    def test_a_certificate_needs_a_solver(self):
        """Whoever counts open paths does not read their reports. So neither a certificate nor a property starts without one."""
        with TemporaryDirectory() as tmp, patch.object(core_solvers, "find", return_value="/nowhere/python"):
            for run in (lambda: core.build(ROOT / "examples/auto/Limits.hence", Path(tmp) / "package", core.BLOCK),
                        lambda: core_property.prove(ROOT / "examples/core/properties/ShareLedger.hence")):
                with self.assertRaisesRegex(RuntimeError, "needs Z3 and cvc5, but `/nowhere/python .* does not answer in /"):
                    run()


# The first is true. The second is false, since 30058 is such a sum, but only the solver finds that out.
SUM = "example" + GOALS.split("example")[1]
CLAIMS = "import Hence.Core.Tactic\n" + SUM + SUM.replace("30000", "30058")
# A solver that says SAID instead of what is right, except to the question with which it starts, and MORE instead of the line
# behind it. BEFORE is the last right answer.
BROKEN = """import subprocess, sys
server = subprocess.Popen([sys.executable, "-B", *sys.argv[1:]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
before = ""
for question in sys.stdin:
    server.stdin.write(question)
    server.stdin.flush()
    right, line, number = server.stdout.readline(), server.stdout.readline(), question.split()[0]
    print(right + line if question.split(" ", 1)[1] == "(assert true)\\n" else SAID + MORE, end="", flush=True)
    before = right
"""


class Broken(unittest.TestCase):
    """An answer counts only for its own question."""
    def proved(self, said, more="line"):
        """Which of the two claims Lean proves with such a solver."""
        with TemporaryDirectory() as tmp:
            program, python, claims = (Path(tmp) / name for name in ("broken.py", "python", "Claims.lean"))
            program.write_text(BROKEN.replace("SAID", said).replace("MORE", more))
            python.write_text(f'#!/bin/sh\nexec "{PYTHON}" -B "{program}" "$@"\n')
            python.chmod(0o700)
            claims.write_text(CLAIMS)
            with patch.object(core_solvers, "find", return_value=str(python)):
                out, err, _ = core.lean(claims)
        lines = [int(n) for n in re.findall(r"^\S+?:(\d+):\d+: error: core_arith: ", out, flags=re.M)]
        self.assertEqual(out.count(": error"), len(lines), out + err)
        return [not any(first <= n < first + 3 for n in lines) for first in (2, 5)]

    def test_a_solver_that_is_right(self):
        self.assertEqual(self.proved("right"), [True, False])

    def test_the_line_behind_an_answer_proves_nothing(self):
        """It is only for the count of hard questions."""
        for more in "hard\\n", "unsat\\n", "unsat hard\\n", "{number} unsat\\n", "{int(number) + 1} unsat\\n", "\\n":
            with self.subTest(more):
                self.assertEqual(self.proved("right", f'f"{more}"'), [True, False])

    def test_a_wrong_answer_is_believed(self):
        """So the false claim reaches the solver, and the tests below say something."""
        self.assertEqual(self.proved('f"{number} unsat\\n"'), [True, True])

    def test_an_answer_to_another_question(self):
        for what, said in (("one question late", "before"), ("each answer twice", "right + right"), ("the wrong number", 'f"{int(number) + 1} unsat\\n"'),
                           ("no number", '"unsat\\n"'), ("more behind the answer", 'f"{number} unsat {number}\\n"')):
            with self.subTest(what):
                self.assertFalse(self.proved(said)[1])


PROGRAMS = (
    ("scripts/core.py", "build", "examples/auto/Limits.hence", "PACKAGE"), ("scripts/core.py", "verify", "examples/auto/Limits.hence", "PACKAGE"),
    ("scripts/core_corpus.py",), ("scripts/core_property.py", "examples/core/properties/ShareLedger.hence"),
    ("untrusted/core_small.py",), ("untrusted/core_suite.py", "--ready"), ("untrusted/core_mutants.py", "examples/auto/Limits.hence"),
    ("untrusted/beta_ci.py", "core-corpus"), ("tests/core/spec/test_claims.py",), ("tests/core/spec/test_properties.py",),
    ("tests/core/spec/test_upgrades.py",))


class Find(unittest.TestCase):
    """Without the solvers no program starts, and an installed one is found without a variable."""
    def setUp(self):
        core_solvers.refused.cache_clear()
        self.addCleanup(core_solvers.refused.cache_clear)

    def test_no_program_goes_on_without_them(self):
        with TemporaryDirectory() as tmp:
            (Path(tmp) / "received").mkdir()
            for program in PROGRAMS:
                with self.subTest(program):
                    args = [x.replace("PACKAGE", f"{tmp}/{'received' if 'verify' in program else 'package'}") for x in program]
                    run = subprocess.run([sys.executable, "-B", *args], cwd=ROOT, text=True, capture_output=True, timeout=60,
                                         env={**os.environ, "HENCE_SOLVER_PYTHON": "/nowhere/python"})
                    self.assertEqual((run.returncode, run.stdout), (1, ""), run.stderr)
                    said = run.stderr.splitlines()
                    self.assertEqual(len(said), 2, run.stderr)
                    self.assertIn("the engine needs Z3 and cvc5", said[0])
                    self.assertIn("/nowhere/python, does not start", said[0])
                    self.assertIn(".work/solvers/bin/pip install -r requirements-solvers.txt", said[1])
            self.assertEqual(os.listdir(tmp), ["received"])

    def test_a_damaged_installation(self):
        """Its user has to remove the folder, and cannot repair the Python in it."""
        with patch.object(core_solvers, "ROOT", Path("/cache/hence") / ("a1" * 32)), patch.dict(os.environ, HENCE_SOLVER_PYTHON="/nowhere/python"), \
                self.assertRaisesRegex(SystemExit, r"cannot be used \(does not start: .*\)\. The engine in /cache/hence/(a1){32} may be damaged\. Remove that folder"):
            core_solvers.find()

    def test_versions(self):
        self.assertIsNone(core_solvers.lacks())
        pins = core_solvers.PINS.read_text()
        for old, new, why in ("z3-solver==", "z3-solver==0.", "has z3-solver .* instead of 0"), ("cvc5==", "cvc5==0.", "has cvc5 .* instead of 0"), \
                ("cvc5==", "no-solver==", "has no no-solver"):
            with TemporaryDirectory() as tmp:
                path = Path(tmp) / "pins"
                path.write_text(pins.replace(old, new))
                with patch.object(core_solvers, "PINS", path):
                    self.assertRegex(core_solvers.lacks(), why)

    def test_an_installation_is_found(self):
        with TemporaryDirectory() as tmp:
            cache = Path(tmp) / "hence"
            python = cache / "ab12/python/bin/python3.12"
            python.parent.mkdir(parents=True)
            python.write_text(f'#!/bin/sh\nexec "{PYTHON}" "$@"\n')
            python.chmod(0o700)
            env = {k: v for k, v in os.environ.items() if k != "HENCE_SOLVER_PYTHON"} | {"XDG_CACHE_HOME": tmp}
            with patch.dict(os.environ, env, clear=True), patch.object(sys, "executable", "/nowhere/python"), \
                    patch.object(core_solvers, "OWN", ".work/no-solvers"):
                cache.chmod(0o777)
                with self.assertRaisesRegex(SystemExit, "/nowhere/python does not start"):
                    core_solvers.find()
                cache.chmod(0o700)
                self.assertEqual(core_solvers.find(), str(python))
                # What this program starts uses the same one.
                self.assertEqual(os.environ["HENCE_SOLVER_PYTHON"], str(python))


# What Z3 does by itself.
ALONE = patch.object(solver_server, "other", lambda _: "unknown")


class Solver(unittest.TestCase):
    def test_hard_queries(self):
        for text in HARD:
            said, asked, searched = work(text)
            self.assertEqual(said, "unsat")
            self.assertLess(asked + searched, solver_server.TOTAL / 2)

    def test_the_order_changes_nothing(self):
        texts = EASY + HARD
        first = {text: work(text) for text in texts}
        for seed in range(4):
            random.Random(seed).shuffle(texts)
            for text in texts:
                self.assertEqual(work(text), first[text])

    def test_products_of_unknowns(self):
        """x·x ≤ y·y gives x ≤ y, but not x < y. Without the first word there is no such query."""
        text = FEW + "(assert (<= (* v0 v0) (* v1 v1)))"
        for goal, said in ("(<= v0 v1)", "unsat"), ("(< v0 v1)", "sat"):
            self.assertEqual(solver_server.answer(f"products {text}(assert (not {goal}))"), said)
        self.assertEqual(solver_server.answer(f"products {text}(check-sat!)"), "unknown")

    def test_the_process_that_lean_starts(self):
        texts = ["(assert true)", *EASY, "(assert (= v0 1))", "(check-sat!)", HARD[0]]
        run = subprocess.run([PYTHON, "scripts/solver_server.py"], cwd=ROOT, text=True, capture_output=True, check=True,
                             input="".join(f"{7 * i} {text}\n" for i, text in enumerate(texts)))
        said = ["sat", "unsat", "unsat", "sat", "sat", "unsat", "unknown", "unknown", "unsat"]
        self.assertEqual(run.stdout.splitlines()[::2], [f"{7 * i} {word}" for i, word in enumerate(said)])
        # The line behind each answer says whether the query went to both solvers. One that Z3 cannot read counts as hard too.
        self.assertEqual(run.stdout.splitlines()[1::2], ["easy"] * 6 + ["hard", "easy", "hard"])

    def test_the_second_solver_decides_what_the_first_does_not(self):
        text = (ROOT / "tests/core/solver_second.smt2").read_text()
        with patch.object(solver_server, "other", lambda _: "unknown"):
            self.assertEqual(solver_server.answer(text), "unknown")
        self.assertEqual(solver_server.answer(text), "unsat")

    def test_a_quick_question_ends_early(self):
        """It gets one attempt of Z3. A hard one stays open then, and the same question without the word is decided."""
        for text in EASY:
            self.assertEqual(solver_server.answer(f"quick {text}"), solver_server.answer(text))
        text = (ROOT / "tests/core/solver_second.smt2").read_text()
        with patch.object(solver_server, "race", side_effect=AssertionError):
            said, asked, searched = work(f"quick {text}")
        self.assertEqual((said, searched), ("unknown", 0))
        self.assertLess(asked, 1.2 * solver_server.QUICK)

    def test_one_answer_is_enough(self):
        def fails():
            raise RuntimeError
        for ways, said in (("unknown", "unsat"), "unsat"), (("sat", "unknown"), "sat"), (("unknown", "unknown"), "unknown"):
            self.assertEqual(solver_server.race(*[lambda way=way: way for way in ways]), said)
        self.assertEqual(solver_server.race(fails, lambda: "unsat"), "unsat")
        self.assertEqual(solver_server.race(fails), "unknown")

    def test_all_cases_count(self):
        # Without room for a direct answer, the server goes through the cases.
        with patch.object(solver_server, "FIRST", 1):
            self.assertEqual([solver_server.answer(text) for text in EASY], ["unsat", "unsat", "sat", "sat", "unsat"])

    @ALONE
    def test_a_forgotten_case_proves_nothing(self):
        split = solver_server.Query.split
        for kept in 0, 1:
            with patch.object(solver_server, "FIRST", 1), \
                    patch.object(solver_server.Query, "split", lambda *args: split(*args)[kept:][:1]):
                self.assertEqual(solver_server.answer(HARD[0]), "unknown")

    def test_the_facts_alone_are_no_contradiction(self):
        # The first two prove that two numbers are equal. There are values with which they are.
        for text in HARD[:2]:
            turned = re.sub(r"\(assert \(not \((= v\d+ v\d+)\)\)\)", r"(assert (\1))", text)
            self.assertNotEqual(turned, text)
            self.assertEqual(solver_server.answer(turned), "sat")

    def test_a_wrong_value_is_not_used(self):
        for value in 3, 4, 40:
            query = solver_server.Query(FEW + "(assert (<= v0 10))")
            with patch.object(solver_unknowns, "combinations", lambda *_: [([2, 0], value), ([1, 1], None)]):
                self.assertEqual(query.check(solver_server.LAST, query.settle(list(query.facts), [])), z3.sat)

    @ALONE
    def test_the_name_of_a_sum_is_new(self):
        # With v0 = d0 + 1, a second meaning of d0 as v0 would be a contradiction.
        text = "(declare-const d0 Int)(assert (<= 0 d0))(declare-const v0 Int)(assert (= v0 (+ d0 1)))"
        with patch.object(solver_server, "FIRST", 1), patch.object(solver_server, "STEP", 1), \
                patch.object(solver_unknowns, "combinations", lambda *_: [([0, 1], None)]):
            self.assertEqual(solver_server.answer(text), "unknown")
            self.assertEqual(solver_server.answer(text.replace("d0", "v1")), "sat")

    @ALONE
    def test_the_limit_ends_a_query(self):
        with patch.object(solver_server, "TOTAL", 100_000):
            self.assertEqual(solver_server.answer(HARD[0]), "unknown")


if __name__ == "__main__":
    unittest.main()
