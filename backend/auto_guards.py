"""Propose redundant implicit debit checks using path constraints.

Only the optimizer imports a solver. The independent bytecode proof still
has to derive each omitted inequality from the source and the path.
"""
from functools import lru_cache


def solver(name):
    if name == "z3":
        import z3 as library
    elif name == "cvc5":
        import cvc5.pythonic as library
    else:
        raise ValueError("expected z3 or cvc5")
    return library


def implies(library, predicates, target):
    # A linear relaxation. Products of variables, division and unfamiliar
    # terms are independent nonnegative integers. Strictly weaken the query
    # on unsupported facts and never remove an edge on an unknown result.
    symbols = {}

    def value(t):
        op, a, *args = t
        if op == "lit":
            return a
        if op == "add":
            return value(a) + value(args[0])
        if op == "sub":
            # Partial subtraction is defined in every satisfied premise.
            return value(a) - value(args[0])
        if op == "mul" and (a[0] == "lit" or args[0][0] == "lit"):
            return value(a) * value(args[0])
        if t not in symbols:
            symbols[t] = library.Int(f"u{len(symbols)}")
        return symbols[t]

    def relation(t, negate=False):
        op, a, b = t
        x, y = value(a), value(b)
        if op == "lt":
            return x >= y if negate else x < y
        if op == "le":
            return x > y if negate else x <= y
        if op == "eq":
            return x != y if negate else x == y
        raise ValueError("non-linear predicate")

    clauses = [relation(t) for t in predicates if t[0] in ("lt", "le", "eq")]
    clauses.append(relation(target, True))
    if any(t is False for t in clauses):
        return True
    constraints = [t for t in clauses if t is not True] + [v >= 0 for v in symbols.values()]
    if not constraints:
        return False
    proof = library.Solver()
    proof.add(*constraints)
    return str(proof.check()) == "unsat"


def redundant(engine, invariants):
    """Make a method-local test. One query per distinct goal in this compilation."""
    lib = solver(engine)

    @lru_cache(maxsize=None)
    def check(test, guards):
        premises = tuple(invariants) + guards
        if implies(lib, premises, test):
            return True
        _, expense, balance = test
        # If a < b and v > 0 then (a*v)/b < v. The same lemma is
        # synthesized independently for a matching DIV in the bytecode.
        if expense[0] == "div" and expense[1][0] == "mul":
            a, b = expense[1][1:]
            if a == balance:
                a, b = b, a
            if b == balance:
                return (implies(lib, premises, ("lt", a, expense[2]))
                        and implies(lib, premises, ("lt", ("lit", 0), balance)))
        return False
    return check
