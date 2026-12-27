"""Answers queries of Lean, one per line, until the input ends.

Each line holds a number and then SMT-LIB declarations and assertions. The answer is the same number with unsat, sat
or unknown; an error is unknown as well. Only unsat is ever used as a proof, and only for the question with this number.
A line behind it says hard if the query went to both solvers, and easy otherwise. That only depends on the work of the first try.

An easy query goes to Z3 alone. A hard one goes to Z3, case by case, and to cvc5 at the same time, and the
first answer counts. These queries are linear. One that multiplies unknowns says so in its first word and
goes to Z3 alone. One that begins with quick is put to Z3 once, with a small limit.

The same query gets the same answer on every machine and after any other queries: it has a context of
its own, and the limits count the work of the solver. A solver that these limits do not stop ends after a time on
the processor, which does not pass faster on a busy machine. The clock only ends one that waits for ever."""
import gc
import os
import re
import select
import signal
import sys

import cvc5
import z3

import solver_unknowns

# Units of work, for one question to Z3 and for a whole query. Z3 does 200,000 to 600,000 in a second,
# so no query comes near the limit of the clock.
FIRST, STEP, LAST, SEARCH, TOTAL = 60_000, 20_000, 400_000, 50_000, 2_000_000
SECONDS, CLOCK = 60, 900
# The same for each of the solvers that try a hard linear query side by side. What they can decide they decide in a few
# seconds. The others would run for the whole minute, since their units do not count how long the numbers are.
HARD = 20
# For a query that only asks whether a proof is worth its effort. The answers that say so come early.
QUICK = 400_000
# For a query with products of unknowns. What Z3 can decide there it decides early.
PRODUCTS = 4_000_000
# The same for cvc5, in its own units. With long coefficients it does no more than 30,000 of them in a second,
# and the queries that only cvc5 decides take fewer than 20,000.
WORK = 200_000


class Query:
    def __init__(self, text):
        self.context, self.asked, self.searched = z3.Context(), 0, 0
        self.facts = z3.parse_smt2_string(text, ctx=self.context)
        self.names = re.findall(r"\(declare-const (\w+) Int\)", text)

    def check(self, work, more=()):
        """What Z3 says about the facts together with more."""
        return self.ask(work, [*self.facts, *more])

    def ask(self, work, statements, logic="QF_LIA"):
        solver = z3.SolverFor(logic, ctx=self.context)
        solver.set(rlimit=work)
        solver.add(*statements)
        said = solver.check()
        # Z3 counts for the whole context.
        self.asked = solver.statistics().get_key_value("rlimit count")
        return said

    def cases(self):
        """Decide by cases: each condition of a choice between two numbers holds, or it does not.

        In the end Z3 has to confirm that the refuted cases are all there are."""
        cases, refuted = [(list(self.facts), [])], []
        while cases:
            if self.asked + self.searched > TOTAL:
                return z3.unknown
            simple, path = cases.pop()
            said = self.check(STEP, path)
            if said == z3.unknown:
                if choices := solver_unknowns.conditions(simple):
                    cases += self.split(choices[0], simple, path)
                    continue
                said = self.check(LAST, self.settle(simple, path))
            if said != z3.unsat:
                return said
            refuted.append(z3.And(z3.BoolVal(True, self.context), *path))
        return z3.unsat if self.ask(LAST, [z3.Not(z3.Or(refuted))]) == z3.unsat else z3.unknown

    def split(self, choice, simple, path):
        """Both cases of a condition: the facts simplified for it, and the conditions so far."""
        return [([z3.simplify(z3.substitute(fact, (choice, z3.BoolVal(value, self.context)))) for fact in simple],
                 [*path, choice if value else z3.Not(choice)]) for value in (True, False)]

    def settle(self, simple, path):
        """The conditions of a case, and the sums of unknowns that have only one value in it.

        The simplified facts only serve to find the sums. Z3 proves each value from the facts as they
        came. A name for a sum rules out no values."""
        self.searched += SEARCH
        more, known = list(path), [z3.Int(x, self.context) for x in self.names]
        for i, (row, value) in enumerate(solver_unknowns.combinations([*simple, *path], self.names)):
            name = z3.Int(f"d{i}", self.context)
            more.append(name == z3.Sum([c * x for c, x in zip(row, known) if c]))
            if value is not None and all(self.check(STEP, [*more, e]) == z3.unsat for e in (name < value, name > value)):
                more.append(name == value)
        return more


# Z3 numbers its terms and uses the numbers of released ones again. If Python released some at any
# time, the numbers would depend on earlier queries, and with them the way of the search. So it does
# that after each query. What is loaded by now stays.
gc.disable()
gc.freeze()


def limited(seconds=SECONDS, clock=CLOCK):
    """Ends this process after so many seconds of its own work, or of any time."""
    signal.setitimer(signal.ITIMER_PROF, seconds)
    signal.alarm(clock)


def answer(text):
    """What is known about the facts."""
    return reply(text)[0]


def reply(text):
    """The answer, and whether the query was hard."""
    try:
        return decide(text)
    finally:
        gc.collect()


def decide(text):
    products, text = text.startswith("products "), text.removeprefix("products ")
    quick, text = text.startswith("quick "), text.removeprefix("quick ")
    if not re.fullmatch(r"[a-zI0-9()\s+*<=>-]+", text):
        return "unknown", False
    query = Query(text)
    if len(query.facts) != text.count("(assert "):
        return "unknown", False
    if products:
        return name(query.ask(PRODUCTS, query.facts, "QF_NIA")), False
    # The names of sums are d0, d1 and so on. They must not occur yet.
    if re.search(r"\bd\d", text):
        return "unknown", False
    if quick:
        return name(query.check(QUICK)), False
    said = query.check(FIRST)
    if said == z3.unknown:
        return race(lambda: name(query.cases()), lambda: other(text)), True
    return name(said), False


def name(said):
    return "unsat" if said == z3.unsat else "sat" if said == z3.sat else "unknown"


def other(text):
    """What cvc5 says. It reads the same text."""
    solver = cvc5.Solver(cvc5.TermManager())
    solver.setOption("rlimit-per", str(WORK))
    solver.setLogic("QF_LIA")
    parser = cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text, "query")
    while not (command := parser.nextCommand()).isNull():
        command.invoke(solver, parser.getSymbolManager())
    said = solver.checkSat()
    return "unsat" if said.isUnsat() else "sat" if said.isSat() else "unknown"


def race(*ways):
    """The first answer of several ways to decide the same query, each in a process of its own. Only a way
    that decides nothing leaves the query to the others."""
    running, said = {}, "unknown"
    try:
        for way in ways:
            out, into = os.pipe()
            pid = os.fork()
            if not pid:
                try:
                    limited(HARD)
                    os.write(into, way().encode())
                finally:
                    os._exit(0)
            os.close(into)
            running[out] = pid
        while running and said == "unknown":
            for out in select.select(list(running), [], [])[0]:
                word = os.read(out, 16).decode()
                if said == "unknown" and word in ("unsat", "sat"):
                    said = word
                finish(out, running.pop(out))
    finally:
        for out, pid in running.items():
            finish(out, pid)
    return said


def finish(out, pid):
    os.close(out)
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    os.waitpid(pid, 0)


if __name__ == "__main__":
    for line in sys.stdin:
        # These signals end the process, and Lean starts another.
        limited()
        number, _, text = line.partition(" ")
        try:
            said, hard = reply(text)
        except z3.Z3Exception:
            said, hard = "unknown", True
        limited(0, 0)
        print(f"{number} {said}\n{'hard' if hard else 'easy'}", flush=True)
