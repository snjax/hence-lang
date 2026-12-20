"""Schedule guards and propose redundant implicit debit checks using path constraints.

Only the optimizer imports a solver. The independent bytecode proof still
has to derive each omitted inequality from the source and the path.
"""
from functools import lru_cache

from backend import auto_stack, auto_word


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


def early_checks(reasons, slots):
    """Move calldata-only failures ahead of potentially cold scalar reads.

    Only commute total leaf comparisons in the pre-write prefix. The whole
    Notice (including payload expressions) must match unless failing the
    early guard implies success of every skipped guard. Never bring partial
    operations or payload lookups across their own preconditions.
    """
    pure = {"arg", "lit", "boolean", "addr", "sender"}

    def leaf(x):
        return x[0] in pure or (x[0] == "scalar" and x[1] in slots)

    def incompatible(test, prior):
        # A failed positivity test forces n = 0. Over Nat, every n ≤ s
        # then holds, for any slot s, independently of its value.
        _, n, _ = prior
        return (prior[0] == "le" and n[0] == "arg" and
                test in (("lt", ("lit", 0), n), ("ne", n, ("lit", 0)), ("ne", ("lit", 0), n)))

    tests, pending = [], []
    for test, why in reasons.items():
        if (test[0] in ("lt", "le", "eq", "ne") and all(map(leaf, test[1:]))
                and (why is None or all(map(leaf, why.args)))):
            if any(x[0] == "scalar" for x in test[1:]):
                pending.append(test)
                continue
            if (any(x[0] == "arg" for x in test[1:])
                    and (why is None or all(x[0] in pure for x in why.args))
                    and all(reasons[p] == why or incompatible(test, p) for p in pending)):
                tests.append(test)
                continue
        # Partial expressions, derived slots and ambiguous errors are barriers.
        tests.extend(pending)
        pending.clear()
        tests.append(test)
    return tests + pending


def preflight(reasons, failures):
    """Propose total, argument-only rejections before the first cold read.

    A fresh check must follow from an original guard even for calls outside
    the profile. The samples only decide whether to try the extra code.
    Restrict the prefix to empty failures before the static-write barrier.
    Keep the original state-dependent inequalities and all later errors.
    """
    early = {}
    for test, why in reasons.items():
        if why is not None or len(test) != 3:
            break
        op, x, y = test
        if (op in ("le", "lt") and x[0] == "arg" and y[0] == "sub"
                and y[1][0] == "lit" and y[2][0] == "scalar"):
            # x <= C - balance implies x <= C. The strict form needs C > 0.
            bound = y[1][1] - (op == "lt")
            guard = "le", x, ("lit", bound)
            if (0 <= bound < 2**256-1 and guard not in reasons
                    and any(args[x[1]] > bound for args in failures)):
                early[guard] = None
            continue
        if op == "eq":
            # The MOD lowering is total for a positive literal divisor.
            rem = auto_stack.remainder(x, y) or auto_stack.remainder(y, x)
            if rem and rem[1][0] == "arg":
                if any(args[rem[1][1]] % rem[2][1] for args in failures):
                    early[test] = None
                continue
        break
    proposal = {**early, **reasons}
    # Stay within the same bounded search used to share guard operands.
    return proposal if len(proposal) <= auto_stack.MAX_TESTS else reasons


def bounded_sums(checks, writes, prior):
    """Propose s + x <= C once the sum fits even on a rejected call.

    Argument bounds must run before the first storage check. The scheduler
    never joins a calldata predicate with a fresh cold read. Entry facts
    must independently prove the original subtraction is defined.
    """
    prefix = []
    for test in checks:
        if (len(test) != 3 or test[0] not in ("le", "lt")
                or test[1][0] != "arg" or test[2][0] != "lit"):
            break
        prefix.append(test)
    if not prefix or len(prefix) == len(checks):
        return checks
    bounds = auto_word.ranges((*prior, *prefix))

    def adjust(test):
        if len(test) != 3:
            return test
        op, x, y = test
        if (op in ("le", "lt") and x[0] == "arg" and y[0] == "sub"
                and y[1][0] == "lit" and y[2][0] == "scalar"):
            _, cap, s = y
            value = writes.get(s[1])
            held = auto_word.upper(s, bounds)
            if (value in (("add", s, x), ("add", x, s)) and held <= cap[1]
                    and held + auto_word.upper(x, bounds) <= auto_word.MAX):
                return op, value, cap
        return test

    return [adjust(t) for t in checks]


def short_guard(test, inputs):
    """Return a word and whether it needs ISZERO before the failure JUMPI."""
    if len(test) != 3:
        return None
    op, x, y = test
    if op in ("eq", "ne"):
        if x[0] in ("lit", "addr", "boolean"):
            x, y = y, x
        if x[0] in ("arg", "sender", "scalar"):
            if y[0] in ("lit", "addr", "boolean") and not y[1]:
                return x, op == "ne"
            # The independent proof must obtain the range from the ABI
            # screen. This reduction would be wrong for unrestricted words.
            if y == ("boolean", True) and x[0] == "arg" and inputs[x[1]] == "bool":
                return x, op == "eq"
    if op == "lt" and x == ("lit", 0):
        return y, True
    return None


def path_charges(code):
    """Compare straight-line stack plans at each guard and on success.

    SSTORE costs and the first cold charge per distinct accessed key are
    common. Include every jump, PUSH width and repeated storage read.
    """
    fee = {0x09: 8, 0x50: 2, 0x02: 5, 0x04: 5, 0x06: 5, 0x33: 2, 0x54: 100, 0x55: 0, 0x57: 10, 0x5f: 2}
    total = pc = 0
    while pc < len(code):
        op = code[pc]
        total += fee.get(op, 3)
        if op == 0x57:
            yield total
        pc += 1 + (op - 0x5f if 0x60 <= op <= 0x7f else 0)
    yield total


def path_charge(code):
    return tuple(path_charges(code))[-1]
