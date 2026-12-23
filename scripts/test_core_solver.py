"""The solver that Lean asks: the same query gets the same answer, and a wrong hint proves nothing.

    python3 -B scripts/test_core_solver.py
"""
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
PYTHON = os.environ.get("HENCE_SOLVER_PYTHON") or sys.executable
if os.environ.get("HENCE_SOLVER_PYTHON") and Path(PYTHON).resolve() != Path(sys.executable).resolve():
    os.execv(PYTHON, [PYTHON, "-B", *sys.argv])
sys.path.insert(0, str(ROOT / "scripts"))
import z3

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

    def test_the_process_that_lean_starts(self):
        run = subprocess.run([PYTHON, "scripts/solver_server.py"], cwd=ROOT, text=True, capture_output=True, check=True,
                             input="\n".join(["(assert true)", *EASY, "(assert (= v0 1))", "(check-sat!)", HARD[0]]) + "\n")
        self.assertEqual(run.stdout.split(), ["sat", "unsat", "unsat", "sat", "sat", "unsat", "unknown", "unknown", "unsat"])

    def test_all_cases_count(self):
        # Without room for a direct answer, the server goes through the cases.
        with patch.object(solver_server, "FIRST", 1):
            self.assertEqual([solver_server.answer(text) for text in EASY], ["unsat", "unsat", "sat", "sat", "unsat"])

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

    def test_the_name_of_a_sum_is_new(self):
        # With v0 = d0 + 1, a second meaning of d0 as v0 would be a contradiction.
        text = "(declare-const d0 Int)(assert (<= 0 d0))(declare-const v0 Int)(assert (= v0 (+ d0 1)))"
        with patch.object(solver_server, "FIRST", 1), patch.object(solver_server, "STEP", 1), \
                patch.object(solver_unknowns, "combinations", lambda *_: [([0, 1], None)]):
            self.assertEqual(solver_server.answer(text), "unknown")
            self.assertEqual(solver_server.answer(text.replace("d0", "v1")), "sat")

    def test_the_limit_ends_a_query(self):
        with patch.object(solver_server, "TOTAL", 100_000):
            self.assertEqual(solver_server.answer(HARD[0]), "unknown")


if __name__ == "__main__":
    unittest.main()
