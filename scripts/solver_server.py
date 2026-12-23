"""Answers linear queries of Lean, one per line, until the input ends.

Each line holds SMT-LIB declarations and assertions. The answer is unsat, sat or
unknown; an error is unknown as well. Only unsat is ever used as a proof."""
import re
import signal
import sys

import z3

LIMIT_MS = 2000


def answer(query):
    if not re.fullmatch(r"[a-zI0-9()\s+*<=>-]+", query):
        return "unknown"
    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=LIMIT_MS)
    constraints = z3.parse_smt2_string(query)
    if len(constraints) != query.count("(assert "):
        return "unknown"
    solver.add(*constraints)
    said = solver.check()
    return "unsat" if said == z3.unsat else "sat" if said == z3.sat else "unknown"


for line in sys.stdin:
    # The solver can miss its own limit. The signal then ends this process, and Lean starts another.
    signal.setitimer(signal.ITIMER_REAL, 3 * LIMIT_MS / 1000)
    try:
        said = answer(line)
    except z3.Z3Exception:
        said = "unknown"
    signal.setitimer(signal.ITIMER_REAL, 0)
    print(said, flush=True)
