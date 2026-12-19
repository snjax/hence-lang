"""One trusted arithmetic query from Lean. A nonzero exit is never a proof."""
import re
import sys

LIMIT_MS = 5000


def solve(name, query):
    # Only the internal translator emits queries. Do not allow an arbitrary
    # solver command (include, reset, push, set-option etc.) in this channel.
    if not 0 < len(query) < 120000 or re.search(r"[^a-zA-Z_0-9()\s+*<=>!-]", query):
        raise ValueError("unsupported arithmetic query")
    depth, assertions = 0, 0
    for token in re.findall(r"[()]|[^\s()]+", query):
        if token == "(":
            depth += 1
            if depth == 1:
                head = True
            elif head:
                raise ValueError("missing command")
        elif token == ")":
            if depth == 0 or head:
                raise ValueError("unbalanced expression")
            depth -= 1
        elif not depth:
            raise ValueError("stray token")
        elif head:
            if token not in ("assert", "declare-const", "declare-fun"):
                raise ValueError("unexpected solver command")
            assertions += token == "assert"
            head = False
    if depth or not assertions:
        raise ValueError("incomplete solver input")
    if name == "z3":
        import z3
        solver = z3.SolverFor("QF_NIA")
        solver.set(timeout=LIMIT_MS)
        constraints = z3.parse_smt2_string(query)
        if len(constraints) != assertions:
            raise ValueError("lost assertion")
        solver.add(*constraints)
        answer = solver.check()
        return "unsat" if answer == z3.unsat else "sat" if answer == z3.sat else "unknown"
    if name == "cvc5":
        import cvc5
        solver = cvc5.Solver(cvc5.TermManager())
        solver.setLogic("QF_NIA")
        solver.setOption("tlimit-per", str(LIMIT_MS))
        parser = cvc5.InputParser(solver)
        parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, query, "hence")
        count = 0
        while True:
            cmd = parser.nextCommand()
            if cmd.isNull():
                break
            if cmd.getCommandName() not in ("declare-fun", "assert"):
                raise ValueError("unexpected solver command")
            count += cmd.getCommandName() == "assert"
            if cmd.invoke(solver, parser.getSymbolManager()).strip():
                raise ValueError("solver command failed")
        if count != assertions:
            raise ValueError("lost assertion")
        answer = solver.checkSat()
        return "unsat" if answer.isUnsat() else "sat" if answer.isSat() else "unknown"
    raise ValueError("unsupported solver")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("expected solver and formula")
    print(solve(*sys.argv[1:]))
