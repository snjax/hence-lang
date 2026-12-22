"""Untrusted scheduler for conditional scalar transitions from the Lean parser.

Guards with reasons leave through separate error encoders. Empty guards
and checked debits use shared exits. After the guards, independent updates
may be stored once their old values are dead. The validator proves all word
bounds and the equivalence to simultaneous updates from the entry invariant.
"""
from collections import Counter
from dataclasses import dataclass, replace
from itertools import combinations
from scripts import auto_fullmath
from scripts.auto_ast import (Image, Split, expr, fold_nat, initial, invariant_terms,
                              obligations, paths, preconditions, rules, unconditional)
from backend import bucket, auto_affine, auto_compact, auto_stack, auto_guards, auto_lanes, auto_word
from backend.generate import OPS, push


def positive(x, premises):
    if x[0] == "lit":
        return x[1] > 0
    if ("lt", ("lit", 0), x) in premises:
        return True
    # 0 < a <= x also discharges the subtraction in (n + x - 1) / x.
    # Testing it with a single ADD would wrap for full-width products.
    if any(t[0] == "le" and t[2] == x and ("lt", ("lit", 0), t[1]) in premises for t in premises):
        return True
    if x[0] == "mul":
        return all(positive(t, premises) for t in x[1:])
    if x[0] == "add":
        return any(positive(t, premises) for t in x[1:])
    return False


def smaller_share(check, premises):
    """Recognize a positive denominator summand without a solver."""
    op, expense, base = check
    if op != "le" or expense[0] != "div" or not positive(base, premises):
        return False
    _, num, denominator = expense
    if num[0] != "mul" or denominator[0] != "add":
        return False
    a, b = num[1:]
    if a == base:
        a, b = b, a
    c, d = denominator[1:]
    if a == d:
        c, d = d, c
    return b == base and a == c and positive(d, premises)


def ceiling(q):
    """Recognize a rounded-up division before word arithmetic."""
    if q[0] == "div":
        _, n, d = q
        if n[0] == "sub" and n[2] == ("lit", 1) and n[1][0] == "add" and n[1][2] == d:
            return n[1][1], d
    return None


def capped(q, cap, guards):
    """ceil(r * cap / (r + t)) <= cap, including scaled products.
    Equality of factors is a hint only. Never drop the definedness checks."""
    parts = ceiling(q)
    if not parts or not positive(parts[1], guards):
        return False

    def flatten(op, t):
        if t[0] == op:
            yield from flatten(op, t[1])
            yield from flatten(op, t[2])
        else:
            yield t

    n, d = parts
    factors = Counter(flatten("mul", n))
    return any(factors == Counter(flatten("mul", ("mul", r, cap))) for r in flatten("add", d))


def proven(check, guards):
    if check in guards:
        return True
    op, x, base = check
    if op == "le" and (x == ("lit", 0) or x == base):
        return True
    if op == "le" and base[0] == "add":
        # Checking d <= x + d with a word ADD would wrap at large x.
        # The summands' own domains are established independently.
        if any(x == v or (x[0] == v[0] == "lit" and x[1] <= v[1]) for v in base[1:]):
            return True
    if op == "le" and base[0] == "lit":
        if ("lt", x, base) in guards:
            return True
        if x[0] == "lit" and x[1] <= base[1]:
            return True
        if x[0] in ("arg", "scalar") and base[1] >= auto_word.MAX:
            return True
    if op == "le" and x == ("lit", 1) and positive(base, guards):
        return True
    if op == "le" and x[0] == "div" and (x[1] == base or capped(x, base, guards)):
        return True
    return (op == "le" and x[0] == "add" and ("le", x[1], base) in guards
            and ("le", x[2], ("sub", base, x[1])) in guards)


def captured(constraints, *, linear=False):
    """Each symbol denotes a value on entry, even for a field being written.

    Normally keep a whole capture as one atom. In the second search, expose
    sums and literal multiples so that different let expressions can share
    a basis. Keep subtraction, division and nonlinear terms opaque.
    """
    snapshots, predicates = {}, []

    def symbol(term):
        if linear:
            if term[0] == "lit":
                return term
            if term[0] == "add" or (term[0] == "mul" and (term[1][0] == "lit" or term[2][0] == "lit")):
                return term[0], symbol(term[1]), symbol(term[2])
        return "scalar", snapshots.setdefault(term, f"${len(snapshots)}")

    for name, (captures, test) in constraints:
        refs = [("scalar", name), *map(symbol, captures)]

        def instantiate(term):
            if term[0] == "arg":
                return refs[term[1]]
            if term[0] == "lit":
                return term
            if len(term) != 3:
                raise ValueError("expected numeric condition on inferred value")
            return term[0], instantiate(term[1]), instantiate(term[2])

        predicates.append(instantiate(test))
    return {k: t for t, k in snapshots.items()}, predicates


def infer(items, writes, invariants, checks, totals=()):
    """Local constraints apply only on exit. Never subtract a supposed copy
    of a postcondition on entry as one could do for a global invariant."""
    constraints = [(name, data) for op, name, data in items if op == "constrain"]
    if not constraints:
        return auto_affine.solve(writes, invariants, checks, totals=totals)
    fixed, predicates = captured(constraints)
    try:
        return auto_affine.absolute({**writes, **fixed}, [*invariants, *predicates], checks)
    except ValueError:
        exposed, rows = captured(constraints, linear=True)
        if exposed == fixed and rows == predicates:
            raise
        return auto_affine.absolute({**writes, **exposed}, [*invariants, *rows], checks)


def project(spec, invariants, pinned):
    fixed = set(dict(initial(spec))) | set(pinned) | set(spec["addresses"])
    groups = []
    choices, inexact = set(), set()
    for m in spec["methods"]:
        writes = set()
        guarded = any(r["guards"] for r in m["body"])
        items = list(rules(unconditional(m["body"])))
        for op, key, _ in items:
            if op not in ("require", "emit") and key is not None:
                writes.add(key)
                (choices if op == "unknown" and not guarded and isinstance(key, str) else fixed).add(key)
        if writes:
            groups.append(writes)
        if not guarded and any(op == "unknown" and isinstance(key, str) for op, key, _ in items):
            try:
                infer(items, simultaneous(items)[1], invariants, preconditions(items))
            except ValueError:
                # Do not start rounding updates which previously lacked a
                # whole-number witness. The actual synthesis must still pass.
                inexact.update(writes)
    return auto_affine.project(invariants, fixed, groups, choices, choices - inexact)


def simultaneous(items, aliases=None):
    """Plan the Nat equation for each target. A credit never funds a debit.

    Compare each debit to the balance left after earlier debits. This works
    even if their mathematical sum would itself overflow an EVM word. Equal
    positive/negative terms cancel only in the final expression. Each guard
    stays in the proof and every target still issues a store on static paths.
    """
    groups = {}
    for op, name, term in items:
        if op not in ("credit", "debit", "assign", "unknown"):
            continue
        if aliases:
            name = aliases.get(name, name)
        bases, plus, minus = groups.setdefault(name, ([], [], []))
        if op == "credit":
            plus.append(fold_nat(term))
        elif op == "debit":
            minus.append(fold_nat(term))
        else:
            bases.append(term)
    costs, writes = [], {}
    for name, (bases, plus, minus) in groups.items():
        if len(bases) > 1:
            raise ValueError(f"multiple bases for {name}")
        base = bases[0] if bases else ("scalar", name)
        if base is None and (plus or minus) and not isinstance(name, tuple):
            raise ValueError(f"cannot mix an inferred base and deltas for {name}")
        # Solvency uses the entry balance even when the other side of a
        # transfer aliases this key and its final value is inferred.
        remaining = ("scalar", name) if base is None else base
        for debit in minus:
            costs.append(("le", debit, remaining))
            remaining = ("sub", remaining, debit)
        if base is None:
            writes[name] = None
            continue
        result = base
        for debit in minus:
            if debit in plus:
                plus.remove(debit)
            else:
                result = ("sub", result, debit)
        for credit in plus:
            result = ("add", result, credit)
        writes[name] = result
    return costs, writes


def on_path(test, facts):
    """Cheap consequences of comparisons in the enclosing branches."""
    if test in facts:
        return True
    if test[0] == "le":
        _, x, y = test
        return any(t in facts for t in (("lt", x, y), ("eq", x, y), ("eq", y, x)))
    return False


def interval_guards(items):
    """Drop bounds implied by an already defined Nat quotient. Definedness
    (including a positive denominator) is checked in normal rule order.
    No parser metadata is needed. Every omission is replayed in Lean."""
    one = ("lit", 1)
    for op, _, q in items:
        if op != "check" or q[0] != "div":
            continue
        _, n, d = q
        for a, b in ((d, q), (q, d)):
            product = ("mul", a, b)
            yield ("le", product, n)
            yield ("lt", n, ("add", product, d))
            yield ("lt", n, ("add", d, product))
            yield ("lt", n, ("mul", d, ("add", q, one)))
            yield ("lt", n, ("mul", ("add", q, one), d))
            if parts := ceiling(q):
                k, _ = parts
                yield ("le", k, product)
                yield ("lt", product, n[1])
                yield ("lt", product, ("add", d, k))


def covered_debits(costs, totals):
    """For any owner, debit ≤ field(owner) ≤ sum(field). Only discard
    matching implicit debits against a direct scalar total. The field
    comparison must survive this pass, even if aliases merged its updates.
    Lean rechecks the resulting program against all source obligations.
    """
    implied = set()
    for _, debit, base in costs:
        if base[0] != "scalar" or not isinstance(base[1], tuple):
            continue
        kind, field, _ = base[1]
        if kind == "field":
            for name, total in totals:
                if name == field and total[0] == "scalar" and isinstance(total[1], str):
                    implied.add(("le", debit, total))
    return (test for test in costs if test not in implied)


def conditions(m, invariants, skip=None, *, totals=()):
    """Split guards at the first operation forbidden to a static caller.

    The order matters. A partial let can reject before a typed require, a
    failing write must still raise a static exception. At the end the
    implicit solvency checks concern the simultaneous ledger equation.
    """
    items = list(rules(m["body"]))
    # Definedness checks already fold literal subtrees. Compare them
    # against the same spelling of facts from the entry invariant.
    invariants = tuple(map(auto_word.constants, invariants))
    normal, sensitive = {}, {}
    facts = m.get("path_conditions", ())
    active = False

    def require(test, *, fold=True):
        if fold:
            test = auto_word.constants(test)
        known = (*facts, *normal, *sensitive)
        premises = (*invariants, *known)
        if on_path(test, facts) or proven(test, premises):
            return
        op, a, b = test
        if op == "ne":
            if positive(a, premises) or (op, b, a) in premises:
                return
            # For a nonnegative integer, x ≠ 0 is the linear formula 0 < x.
            if skip and skip(("lt", b, a), known):
                return
        elif (skip(test, known) if skip else smaller_share(test, premises)):
            return
        (sensitive if active else normal).setdefault(test, None)

    def domain(test):
        # MAX - result is defined iff the final Nat fits a word. Do
        # not evaluate a potentially overflowing sum before comparing
        # it to MAX. Keep the guard on its side of the static barrier.
        test = auto_word.constants(test)
        if test[0] == "le" and test[2] == ("lit", auto_word.MAX) and test[1][0] in ("add", "div"):
            premises = (*invariants, *facts, *normal, *sensitive)
            for bound in auto_word.storage_bounds(test[1], premises):
                require(bound, fold=False)
        else:
            require(test, fold=False)

    def defined(tree):
        for test in obligations(tree):
            domain(test)

    intervals = set(interval_guards(items))
    for test, (explicit, why) in preconditions(items).items():
        if explicit:
            # Relocated payloads must retain their original order.
            if why is not None or (test not in intervals and not on_path(fold_nat(test), facts)):
                normal.setdefault(auto_word.constants(test), why)
        else:
            domain(test)
    for op, key, x in items:
        if op == "require":
            continue
        if op != "check":
            active = True
        if active:
            if op == "emit":
                for arg in key.args:
                    defined(arg)
            elif op != "constrain" and x is not None:
                defined(x)
    costs, writes = simultaneous(items, m.get("aliases"))
    for cost in covered_debits(costs, totals):
        require(cost)
    if m["output"] != "unit":
        # Discharging division and subtraction belongs to the original
        # expression. Only its value may erase a partial operand of * 0.
        source = expr(m["result"])
        defined(source)
        result = auto_word.constants(source, guarded=True)
        # Conversion can fail only after the explicit guards and the
        # static-effect barrier. Keep it separate from Nat definedness.
        if m["output"] == "uint":
            premises = (*invariants, *facts, *normal, *sensitive)
            for test in auto_word.checks(result, premises):
                require(test, fold=False)
    return normal, list(sensitive), writes


def expressions(slots, derived, entry=(), quotients=()):
    code, stack = bytearray(), list(entry)

    def emit(*items):
        for v in items:
            if isinstance(v, int):
                code.extend(push(v))
            else:
                code.append(OPS[v])

    def compute(x):
        k = x[0]
        if k == "mul" and all(auto_word.pair(v) for v in x[1:]):
            raise ValueError("Auto cannot yet multiply two 512-bit inputs")
        if auto_word.pair(x):
            raise ValueError("Auto cannot lower this expression on a two-word UInt input")
        if x in stack[:16] and (k != "lit" or x[1] > 255):
            emit(f"DUP{stack.index(x)+1}")
        elif x in quotients:
            operands, block = quotients[x]
            for term in reversed(operands):
                compute(term)
            code.extend(block)
            del stack[:3]
        elif k in ("lit", "addr", "boolean"):
            emit(int(x[1]))
        elif k == "sub" and x[1] == ("lit", 2**256 - 1):
            compute(x[2])
            emit("NOT")
            stack.pop(0)
        elif k == "sender":
            emit("CALLER")
        elif k == "arg":
            emit(4 + 32*x[1], "LOAD")
        elif k in ("scalar", "word"):
            if k == "scalar" and x[1] in derived:
                compute(derived[x[1]])
                stack[0] = x
                return
            code.extend(auto_stack.slot_address(slots, x[1])[0])
            emit("SLOAD")
        else:
            compute(x[2])
            compute(x[1])
            emit({"mod":"MOD", "add":"ADD", "sub":"SUB", "mul":"MUL", "div":"DIV",
                  "le":"GT", "lt":"LT", "eq":"EQ", "ne":"EQ"}[k])
            if k in ("le", "ne"):
                emit("ISZERO")
            del stack[:2]
        stack.insert(0, x)

    return code, stack, emit, compute


@dataclass(frozen=True)
class Branch:
    prefix: bytes
    off: object
    on: object


def continuation_terms(tree):
    """Words still needed below a split, after deleting implied checks."""
    if isinstance(tree, Split):
        yield tree.test
        yield from continuation_terms(tree.on)
        yield from continuation_terms(tree.off)
        return
    method, (reasons, implicit, writes) = tree
    yield from reasons
    yield from implicit
    yield from (v for v in writes.values() if v is not None)
    if method["output"] != "unit":
        yield expr(method["result"])
    for op, key, _ in rules(method["body"]):
        if op == "emit":
            yield from key.args
    for reason in reasons.values():
        if reason is not None:
            yield from reason.args


def shared_debits(method, tree, slots, *, early_exits=False):
    """Factor consecutive checks on one entry balance before alias decisions.

    Only unconditional paths qualify. Their implicit reverts have the same
    static barrier in every arm. Match all leaf comparisons including their
    order. Equal owners may otherwise merge two debits.
    """
    if not isinstance(tree, Split) or any(r["guards"] for r in method["body"]):
        return None

    def leaves(t):
        if isinstance(t, Split):
            yield from leaves(t.off)
            yield from leaves(t.on)
        else:
            yield t[1]

    arms = iter(leaves(tree))
    explicit, tests, _ = next(arms)
    if explicit or not 2 <= len(tests) <= 4:
        return None
    if any(early or implicit != tests for early, implicit, _ in arms):
        return None
    base = remaining = tests[0][2]
    if base[0] != "scalar" or not isinstance(slots.get(base[1]), auto_stack.FieldSlot):
        return None
    for op, amount, balance in tests:
        if op != "le" or amount[0] != "arg" or balance != remaining:
            return None
        remaining = ("sub", remaining, amount)
    # Only the entry balance is needed on every arm. A canceled debit
    # leaves one or more of the intermediate differences unused.
    live = (base,)

    def prefix(denied):
        code = auto_stack.plan(slots, [], tests, {}, list(live), denied, 0, set())
        if code is None or early_exits:
            return code, ()
        return auto_stack.keep_debit_key(code, slots, base[1])

    if prefix(1)[0] is None:
        return None

    def strip(t):
        if isinstance(t, Split):
            return Split(t.test, strip(t.off), strip(t.on))
        arm, (normal, _, writes) = t
        return arm, (normal, [], writes)

    return prefix, strip(tree), live


def decision(tree, inputs, slots, derived, fast_guards, entry, *, reuse=True):
    """Retain shared operands below the JUMPI flag, in both continuations.

    Never hoist reads into paths that would skip them. Only values used by
    this very predicate can enter the cache. Reserve two free stack slots
    for the bounded search even if many nested predicates share values.
    """
    unary = auto_guards.short_guard(tree.test, inputs) if fast_guards else None
    predicate = unary[0] if unary else tree.test
    uses = {v for child in (tree.on, tree.off) for t in continuation_terms(child)
            for v in auto_stack.nodes(t) if v[0] in ("scalar", "arg")}
    words = dict.fromkeys(v for v in auto_stack.nodes(predicate) if v in uses and v not in entry)
    # Prefer an old storage word over a cheap calldata reload, and put
    # storage on top for operations that subtract an argument from it.
    keep = sorted(words, key=lambda x: x[0] != "scalar")[:auto_stack.LIMIT - 2 - len(entry)]
    buf, stack, emit, compute = expressions(slots, derived, entry)
    if reuse:
        for word in reversed(keep):
            compute(word)
    compute(predicate)
    if unary and not unary[1]:
        emit("ISZERO")
    return bytes(buf), tuple(stack[1:])


def lower_tests(reasons, implicit, prior):
    """Split each fraction under facts established *before* that guard.

    The failing predicate cannot justify its own operands or typed payload.
    Never collapse distinct branches through normalization.
    """
    known = list(prior)
    explicit, sensitive = {}, []
    for test, why in reasons.items():
        key = auto_word.quotient(test, known)
        if key in explicit:
            return reasons, implicit
        if why:
            why = replace(why, args=tuple(auto_word.quotient(fold_nat(t), known) for t in why.args))
        explicit[key] = why
        known.append(test)
    for test in implicit:
        key = auto_word.quotient(auto_word.scaled_debit(test, known), known)
        if key in explicit or key in sensitive:
            return reasons, implicit
        sensitive.append(key)
        known.append(test)
    return explicit, sensitive


def check_owners(writes, facts):
    """Only simultaneous writes to a shared bank need explicit separation."""
    fields = [key for key in writes if isinstance(key, tuple)]
    for left, right in combinations(fields, 2):
        if auto_stack.family(left) != auto_stack.family(right):
            continue
        a, b = left[2], right[2]
        if ("ne", a, b) not in facts and ("ne", b, a) not in facts:
            raise ValueError("multiple owners of one field may alias on the same path")


def full_product(t, premises):
    """Recover full-width floor or ceiling after solving and folding."""
    round_up = True
    match t:
        case ("div", ("add", ("mul", x, y), ("lit", b)), ("lit", k) as d) if k == b + 1:
            pass
        case ("div", ("sub", ("add", ("mul", x, y), k), ("lit", 1)), d) if k == d:
            pass
        case ("div", ("mul", x, y), d):
            round_up = False
        case _:
            return
    bounds = auto_word.ranges(premises)
    if (auto_word.upper(t[1], bounds) > auto_word.MAX
            and all(auto_word.upper(v, bounds) <= auto_word.MAX for v in (x, y, d))):
        return (x, y, d), round_up


def scaled_down(parts, premises):
    """For a positive divisor, x <= d bounds even ceil(x*y/d) by y."""
    (x, y, d), _ = parts
    return any(v == d or ("le", v, d) in premises for v in (x, y))


def local_divisions(prior, tests, outputs, *, narrow=None):
    """Select word-sized quotients with a wider numerator or divisor.

    A local solution can feed both a debit check and several writes.
    Narrow it using earlier facts or a checked high word at first use.
    No later guard can justify truncating an earlier operand.
    """
    known, seen, selected = list(prior), set(), {}
    for i, root in enumerate((*tests, *outputs)):
        for term in auto_stack.nodes(root):
            if term[0] != "div" or term in seen:
                continue
            seen.add(term)
            parts = full_product(term, known)
            if parts and scaled_down(parts, known):
                operands, up = parts
                selected[term] = operands, auto_fullmath.block(False, round_up=up)
                continue
            if parts and narrow and i < len(tests) and (tail := narrow(root, term)):
                operands, up = parts
                selected[term] = operands, auto_fullmath.block(True, round_up=up) + tail
                continue
            _, numerator, d = term
            if d[0] != "add":
                continue
            # A one-word numerator divided by a two-word sum. Its ceiling
            # also fits one word, even if n+d-1 would take 258 bits.
            bounds = auto_word.ranges(known)
            up = ceiling(term)
            args = (*d[1:], up[0] if up else numerator)
            if (all(auto_word.upper(t, bounds) <= auto_word.MAX for t in args)
                    and any(auto_word.upper(t, bounds) > auto_word.MAX for t in (d, numerator))):
                selected[term] = args, auto_fullmath.SUM_UP if up else auto_fullmath.SUM_DOWN
        if i < len(tests):
            known.append(root)
    return selected


def nonzero_sum(test):
    if test[0] == "ne" and test[1][0] == "add" and test[2] == ("lit", 0):
        return test[1]


def simplify_bias(reasons):
    """Drop 1 <= n+d immediately before d != 0 with the same empty error."""
    result = {}
    for test, why in reasons.items():
        if result and why is None and test[0] == "ne" and test[2] == ("lit", 0):
            # Both failures revert empty. For d > 0 the mathematical sum
            # n + d is positive even when it would wrap in a single word.
            d = test[1]
            previous = next(reversed(result))
            if (previous[:2] == ("le", ("lit", 1)) and previous[2][0] == "add"
                    and previous[2][2] == d and result[previous] is None):
                del result[previous]
        result[test] = why
    return result


def split_product(t, premises):
    if t[0] == "mul":
        bounds = auto_word.ranges(premises)
        if (auto_word.upper(t, bounds) > auto_word.MAX
                and all(auto_word.upper(v, bounds) <= auto_word.MAX for v in t[1:])):
            return t[1:]


def resolve_writes(m, needed, invariants, derived, packing, totals):
    """Solve each transition once, before choosing storage or scheduling reads."""
    reasons, implicit, assignments = needed
    checks, writes = list(reasons), assignments.copy()
    lanes = {field for p in packing for field in (p.low, p.high)}
    if any(x is None and (name not in derived or name in lanes) for name, x in writes.items()):
        writes.update(infer(rules(m["body"]), writes, invariants, checks, totals))
    for name in derived.keys() - lanes:
        writes.pop(name, None)
    auto_lanes.merge(writes, packing)
    check_owners(writes, (*m.get("path_conditions", ()), *checks))
    premises = (*invariants, *m.get("path_conditions", ()), *checks, *implicit)
    writes = {k: auto_word.quotient(fold_nat(t, guarded=True), premises) for k, t in writes.items()}
    return writes, premises


def reserve_limbs(writes, premises, slots, wide, spare):
    """Every arm writing a field has to agree on its representation."""
    for name, term in writes.items():
        if name not in slots or name in wide:
            continue
        if parts := full_product(term, premises):
            if scaled_down(parts, premises):
                continue
        elif not auto_word.pair(term) and not split_product(term, premises):
            continue
        if (hi := next(spare, None)) is None:
            raise ValueError("two-word field exceeds the scalar slot budget")
        wide[name] = hi


def schedule(m, slots, denied, invariants, reject, derived, needed, *, debit_heads=None,
             failures=None, events=None, fast_guards=True, early_exits=False, entry=(), packing=(),
             inherited=(), wide_slots=None, explain=None):
    """Produce an initial candidate. Unproved domain conditions fail the build."""
    words = {"uint", "address", "bool"}
    wide_slots = wide_slots or {}
    if set(m["inputs"]) - words - {"uintHi", "uintLo"} or len(m["inputs"]) > 7 or m["output"] not in words | {"unit"}:
        raise ValueError("expected at most seven static ABI input words and an optional one-word result")
    reasons, implicit, writes = needed
    checks = list(reasons)
    emissions = []
    for op, name, _ in rules(m["body"]):
        if op == "emit":
            mask, tag = events[name.name]
            if len(mask) != len(name.args) or sum(mask) > 3:
                raise ValueError("invalid event fields")
            emissions.append((mask, tag, name.args))
    physical = slots | {("high", name): slot for name, slot in wide_slots.items()}

    def limbs(value):
        if value[0] == "scalar" and value[1] in wide_slots:
            return ("word", ("high", value[1])), value
        return auto_word.pair(value)

    # Implicit debit checks occur after the static-write check in the DSL.
    # On static calls, failure must be exceptional even if underfunded.
    def guard(test, static_sensitive=False):
        op = test[0]
        left = right = None
        if op in ("le", "lt", "eq", "ne"):
            x, y = test[1:]
            left, right = limbs(x), limbs(y)
        unary = auto_guards.short_guard(test, m["inputs"]) if fast_guards or left or right else None
        if (total := nonzero_sum(test)) and total in wide_checks:
            compute(total[2])
            compute(total[1])
            emit("OR", "ISZERO")
            del stack[:2]
        elif unary and (parts := limbs(unary[0])):
            compute(parts[0])
            compute(parts[1])
            emit("OR")
            if unary[1]:
                emit("ISZERO")
            del stack[:2]
        elif op in ("le", "lt") and (left or right):
            # A failed x < y is y <= x. Zero-extend a single word.
            a, b = left or (("lit", 0), x), right or (("lit", 0), y)
            for term in reversed(a+b if op == "le" else b+a):
                compute(term)
            code.extend(auto_fullmath.GE)
            if op == "le":
                emit("ISZERO")
            del stack[:4]
        elif unary:
            x, inverted = unary
            compute(x)
            if inverted:
                emit("ISZERO")
            stack.pop(0)
        elif auto_stack.condition(test)[0] == "product":
            compute(test[1][2])
            compute(test[1][1])
            code.extend(auto_stack.PRODUCT)
            del stack[:2]
        elif test[0] in ("le", "ne"):
            compute(test[2])
            compute(test[1])
            emit("GT" if test[0] == "le" else "EQ")
            del stack[:2]
        else:
            compute(test)
            emit("ISZERO")
            stack.pop(0)
        if static_sensitive and debit_heads is not None:
            debit_heads.add(auto_stack.static_head(slots, stack))
        reason = None if static_sensitive else reasons.get(test)
        if reason is not None:
            edges.append((len(code)+1, stack[:], reason))
            emit(256, "JUMPI")  # PUSH2, relocated after final layout
        else:
            emit(denied if static_sensitive else reject, "JUMPI")

    answers = [] if m["output"] == "unit" else [auto_word.constants(expr(m["result"]), guarded=True)]
    # All expressions refer to the same entry state. Keep payload words,
    # then indexed topics, in declaration order under the pending writes.
    fields = [arg for mask, _, args in emissions for indexed in (False, True)
              for flag, arg in zip(mask, args) if flag == indexed]
    prior = (*invariants, *m.get("path_conditions", ()))
    premises = (*prior, *checks, *implicit)
    reasons, implicit = lower_tests(simplify_bias(reasons), implicit, prior)
    checks = list(reasons)
    answers = [auto_word.quotient(t, premises) for t in answers]
    # Apply the same Nat reductions after inference and packing, without
    # erasing the original expression's debit checks or static barrier.
    fields = [auto_word.quotient(fold_nat(t, guarded=True), premises) for t in fields]
    outputs = answers + fields[::-1] + list(reversed(writes.values()))

    high_only = set()

    def narrow(test, q):
        # A checked sum a + b <= MAX lowers to a <= MAX - b. Either
        # summand must itself fit. Test the quotient's high word before
        # NOT or comparison can discard it, preserving the low word.
        if test[0] != "le" or reasons.get(test) is not None:
            return
        _, x, y = test
        limit = "lit", auto_word.MAX
        if q == x and y == limit:
            high_only.add(test)
        elif y[:2] != ("sub", limit) or q not in (x, y[2]):
            return
        sensitive = test in implicit
        if sensitive and debit_heads is not None:
            debit_heads.add(None)  # low word on top, no warm storage key
        return b"\x90" + push(denied if sensitive else reject) + b"\x57"

    products = {t: parts for t in writes.values() if (parts := full_product(t, premises))}
    quotients = local_divisions(prior, checks + implicit, outputs, narrow=narrow)
    bounds = auto_word.ranges(prior)
    wide_checks = {d for test in checks + implicit if (d := nonzero_sum(test))
                   and auto_word.upper(d, bounds) > auto_word.MAX}
    code, stack, emit, compute = expressions(physical, derived, entry, quotients)
    multi = bool(wide_checks or quotients or products or "uintHi" in m["inputs"] or writes.keys() & wide_slots.keys()
                 or any(limbs(t) for test in checks + implicit for t in test[1:])
                 or any(x[0] == "scalar" and x[1] in wide_slots for x in answers))

    if explain is not None:
        explain.arithmetic(m, products, quotients, wide_checks, wide_slots, writes)

    # For a large binary radix, the remainder can use a short generated
    # mask (smaller init code) or PUSHn (lower execution cost). Compare
    # their emitted bytes to DIV/MOD, which can share a single divisor.
    # The workload search tries both priorities on actual transactions.
    wide = auto_stack.wide_radices(outputs) if not packing else set()

    def attempt(order, **opts):
        if multi:
            return None, set(), []
        heads, exits = set(), []
        plan = auto_stack.plan(slots, order, implicit, writes, answers, denied, reject, heads,
                               fields=fields, reasons=reasons, edges=exits, entry=entry,
                               facts=m.get("path_conditions", ()), derived=derived, **opts)
        return plan, heads, exits

    def candidate(order, *, shifts=None):
        direct = attempt(order)
        options = [dict(wide=wide, compact_masks=c) for c in (True, False)] if wide else []
        if shifts:
            options.append(dict(wide=wide, shifts=shifts))
        if not options:
            return direct
        choices = [direct]
        before = tuple(auto_guards.path_charges(direct[0])) if direct[0] is not None else ()
        for option in options:
            trial = attempt(order, **option)
            body = trial[0]
            if body is None:
                continue
            if before:
                after = tuple(auto_guards.path_charges(body))
                if (len(body) > len(direct[0]) or len(after) != len(before)
                        or any(x > y for x, y in zip(after, before))):
                    continue
            choices.append(trial)

        def rank(choice):
            n, cost = len(choice[0]), auto_guards.path_charge(choice[0])
            return (cost, n) if early_exits else (n, cost)
        return min((c for c in choices if c[0] is not None), key=rank, default=direct)

    planned, heads, edges = candidate(checks)
    if fast_guards:
        early = auto_guards.early_checks(reasons, slots)
        if early != checks:
            trial, warmed, exits = candidate(early)
            # An OR-joined branch can be cheaper than splitting around
            # SLOAD. Trade success gas against rejection gas only when
            # measuring both plans in a workload.
            if early_exits or planned is None or (
                    trial is not None and auto_guards.path_charge(trial) <= auto_guards.path_charge(planned)):
                planned, heads, edges, checks = trial, warmed, exits, early
    # Reuse the new balance in the guard and the store. Compare the actual
    # stack schedules, including rejection exits. Keep ties deterministic.
    if planned is not None and writes and not (implicit or any(reasons.values())):
        summed = auto_guards.bounded_sums(checks, writes, prior)
        if summed != checks:
            # bounded_sums established that ADD fits on both exits.
            # Try high-bit checks alongside literal bounds, keeping the
            # first calldata rejection before any fresh storage access.
            trial, warmed, exits = candidate(summed, shifts=auto_stack.binary_bounds(summed))
            if trial is not None and len(trial) <= len(planned):
                old, new = (tuple(auto_guards.path_charges(c)) for c in (planned, trial))
                if (len(old) == len(new) and all(x <= y for x, y in zip(new, old))
                        and (len(trial) < len(planned) or new != old)):
                    planned, heads, edges = trial, warmed, exits
    # A short bounded addition can avoid an entire mask literal. Keep the
    # direct path available to workloads which prioritize early rejections.
    if (not multi and not early_exits and len(checks) == 1 and not reasons[checks[0]]
            and not (implicit or entry or emissions or derived or packing)):
        fused = auto_stack.capacity_plan(slots, checks[0], writes, answers, reject,
                                         auto_word.ranges(prior), wide)
        if fused is not None and (planned is None or (
                len(fused) < len(planned) and auto_guards.path_charge(fused) <= auto_guards.path_charge(planned))):
            planned = fused
    if debit_heads is not None:
        debit_heads.update(heads)

    def leaves(x):
        if x[0] in ("scalar", "arg"):
            yield x
        elif len(x) == 3:
            yield from leaves(x[2])
            yield from leaves(x[1])

    # Cache repeated loads on the stack only when their first consumer is
    # reached. An earlier rejection must not pay for any later cold read.
    uses = Counter(k for x in checks + implicit + list(dict.fromkeys(outputs)) for k in leaves(x))

    # Count demands in the expression DAG. A repeated child inside a
    # repeated parent need not be saved if only its parent has two users.
    users = Counter()

    def visit(t):
        users[t] += 1
        if len(t) == 3 and users[t] == 1:
            visit(t[1])
            visit(t[2])

    for test in checks + implicit:
        condition = auto_stack.condition(test)
        visit(condition if condition[0] == "product" else test)
    for t in dict.fromkeys(outputs):
        visit(t)
    # Keep a common long radix for DIV and MOD on the fallback path
    # when the full stack search exhausted its exploration budget.
    divisors = Counter(t[2] for t in users if t[0] in ("div", "mod")
                       and t[2][0] == "lit" and t[2][1] > 255)

    def shared(t):
        if divisors[t] >= 3 and t not in stack and len(stack) < 8:
            compute(t)
        if len(t) == 3 and t not in stack:
            shared(t[2])
            shared(t[1])
            if t[0] in ("mul", "div", "mod", "add", "sub") and users[t] > 1 and len(stack) < 10:
                compute(t)

    def cache(roots):
        if multi:
            return
        for root in roots:
            for k in leaves(root):
                if uses[k] >= (2 if k[0] == "scalar" else 3) and k not in stack and len(stack) < 10:
                    compute(k)
        for root in roots:
            shared(root)

    if planned is not None:
        code.extend(planned)
    else:
        for test in checks + implicit:
            if test in high_only:
                # The high-word jump already tests the entire q <= MAX.
                compute(test[1])
                continue
            # Materialize only the guard operands. A product guard tests
            # y <= MAX/x, so x*y may only be cached on its success path.
            condition = auto_stack.condition(test)
            cache(condition[1:] if condition[0] == "product" else [test])
            # First use on a live path. Save the complete division, never
            # the wrapping intermediate product, for the remaining users.
            if quotients:
                for v in auto_stack.nodes(test):
                    if v in quotients and v not in stack[:16] and users[v] > 1:
                        compute(v)
            guard(test, test in implicit)
        cache(outputs)
        for x in answers:
            if x[0] == "scalar" and x[1] in wide_slots:
                emit(wide_slots[x[1]], "SLOAD", reject, "JUMPI")
            compute(pair[1] if (pair := auto_word.pair(x)) else x)
        for x in reversed(fields):
            compute(x)
        for name, x in reversed(writes.items()):
            keep = name in wide_slots
            if x in products and (keep or x not in quotients):
                operands, round_up = products[x]
                for term in reversed(operands):
                    compute(term)
                code.extend(auto_fullmath.block(keep, round_up=round_up))
                stack[:3] = [("low", x), ("high", x)] if keep else [x]
            elif keep and (operands := split_product(x, premises)):
                for term in reversed(operands):
                    compute(term)
                code.extend(auto_fullmath.WIDE)
                emit("SWAP1")
                stack[:2] = [("low", x), ("high", x)]
            elif keep and (pair := auto_word.pair(x)):
                compute(pair[0])
                compute(pair[1])
            else:
                if keep:
                    compute(("lit", 0))
                compute(x)
        for name in writes:
            code.extend(auto_stack.slot_address(slots, name)[0])
            emit("SSTORE")
            if name in wide_slots:
                emit(wide_slots[name], "SSTORE")
    if not early_exits and not multi:
        auto_stack.reuse_keys(code, edges, slots, writes, len(entry), inherited)
    offset = 0
    for mask, tag, _ in emissions:
        words = len(mask) - sum(mask)
        code.extend(b"\x59\x52" * words)
        code.extend(b"\x7f" + tag.to_bytes(32, "big"))
        emit(32 * words, offset)
        code.append(0xa1 + sum(mask))
        offset += 32 * words
    if m["output"] == "unit":
        emit("STOP")
    elif emissions:
        emit("MSIZE", "STORE", 32, offset, "RETURN")
    else:
        emit(0, "STORE", "MSIZE", 0, "RETURN")
    trunk = bytes(code)
    if failures is not None:
        for position, live, reason in edges:
            # A rejected guard owns its copy of the current stack. No
            # payload read or arithmetic is hoisted onto the success path.
            stack[:] = live
            code.clear()
            emit("DEST")
            # A terminating encoder consumes the top of the stack. A
            # matching payload already there needs no defensive DUP.
            if not fast_guards or tuple(live[:len(reason.args)]) != reason.args:
                for arg in reversed(reason.args):
                    compute(arg)
            failures.append((position, bytes(code), reason))
    elif edges and debit_heads is None:
        raise ValueError("typed guards require relocation")
    return trunk


def narrow_guards(code, failures):
    """Shrink only the explicit fixups. All label addresses are resolved later."""
    short, edges = bytearray(), []
    start = 0
    for pos, prefix, reason in failures:
        assert pos > start and code[pos-1] == 0x61
        short.extend(code[start:pos-1])
        short.append(0x60)
        edges.append((len(short), prefix, reason))
        short.append(0)
        start = pos + 2
    short.extend(code[start:])
    return bytes(short), edges


def link_errors(image, handlers, tags, *, fast_guards=True):
    code, positions = bytearray(image.runtime), {}
    def trailer(why):
        n = len(why.args)
        tag = tags[why.name]
        # PUSH4 tag, append all words, skip the 28 selector pad bytes.
        return (b"\x63" + tag.to_bytes(4, "big")
                + b"\x59\x52" * (n+1) + push(4+32*n) + push(28) + b"\xfd")

    # The same calldata payload can be live at different stack depths
    # after scheduling. A shared loader avoids duplicating the encoder.
    encoders = {}
    if fast_guards:
        for failures in handlers:
            for _, edge, why in failures:
                if why is not None and all(arg[0] == "arg" for arg in why.args):
                    encoders.setdefault(why, set()).add(edge)
    common, shared = {}, {}
    for why, paths in encoders.items():
        if len(paths) > 1:
            loader = b"\x5b" + b"".join(push(4 + 32*j) + b"\x35" for _, j in reversed(why.args))
            if len(paths) == 2 and b"\x5b" in paths:
                # Two entries share one trailer: a preceding stack
                # adjustment falls through to an already ordered entry.
                prefix, = paths - {b"\x5b"}
                if len(prefix) + 1 <= len(loader):
                    shared[why] = prefix
                    continue
            if len(loader) < sum(map(len, paths)) + (len(paths)-1) * len(trailer(why)):
                common[why] = loader
    for pc, failures in zip(image.starts, handlers):
        for position, prologue, why in failures:
            offset = pc + position
            size = code[offset-1] - 0x5f
            assert size in (1, 2)
            if why is None:
                # Forward conditional within the same method.
                target = pc + prologue
                assert offset < target and code[target] == 0x5b
                code[offset:offset+size] = target.to_bytes(size, "big")
                continue
            if why in shared:
                prefix = shared[why]
                pad = prefix + b"\x5b" + trailer(why)
                delta = 0 if prefix == prologue else len(prefix)
            else:
                pad = common.get(why, prologue) + trailer(why)
                delta = 0
            if pad not in positions:
                positions[pad] = len(code)
                code.extend(pad)
            code[offset:offset+size] = (positions[pad] + delta).to_bytes(size, "big")
    image.runtime = bytes(code)
    return image


def prefix(tags, entries, mode):
    if mode == "linear":
        return bytes.fromhex("5f3560e01c") + b"".join(
            bucket.branch(t, p) for t, p in zip(tags, entries)) + bucket.refusal(None)
    return bucket.prefix(dict(zip(tags, entries)), None, mode, sized_arms=True)


def allocate(spec, invariants, compact, pinned, *, pack=False, fixed=(), reserved=()):
    """Keep physical slots by field name. This proposes a layout, not an upgrade proof."""
    names = spec["scalars"] + spec["addresses"]
    if not isinstance(pinned, dict) or not set(pinned) <= set(names):
        raise ValueError("an earlier physical field is missing")
    if (any(type(k) is not int or not 0 <= k < 256 for k in pinned.values())
            or len(set(pinned.values())) != len(pinned)):
        raise ValueError("invalid fixed slots")
    held = set(pinned).union(p.high for p in fixed)
    derived = project(spec, invariants, held) if compact else {}
    packing = ()
    if pack or fixed:
        fields = [k for k in spec["scalars"] if k not in derived]
        packing = auto_lanes.choose(fields, invariants, fixed)
    omitted = {p.high for p in packing}
    free = iter(i for i in range(256) if i not in pinned.values() and i not in reserved)
    slots = {}
    for name in names:
        if name in pinned:
            slots[name] = pinned[name]
        elif name not in derived and name not in omitted:
            i = next(free, None)
            if i is None:
                raise ValueError("no free scalar slots")
            slots[name] = i
    return slots, derived, packing


def field_layout(slots, fields, inputs):
    """Keep ABI-dependent keys local to the method, outside Image.slots."""
    if not fields:
        return slots
    if len(fields) > 255 or len(set(fields)) != len(fields):
        raise ValueError("expected at most 255 distinct address fields")
    owners = [("sender", None)] + [("arg", i) for i, ty in enumerate(inputs) if ty == "address"]
    return {**slots, **{("field", name, owner): auto_stack.FieldSlot(bank, owner)
                        for bank, name in enumerate(fields, 1) for owner in owners}}


def compile_ast(data, *, router=None, compact=True, smt=None, pinned=None, fast_guards=True,
                weights=None, early_exits=False, pack=False, fixed=(), balance=True, failures=None,
                banks=(), existing_wide=None, explain=None, preface=None):
    if preface is not None and router != "linear":
        raise ValueError("an indexed preface requires a linear router")
    spec = data["ast"]["contract"]
    tags = data["selectors"]
    errors = dict(zip((e["name"] for e in spec.get("errors", [])), data.get("errorTags", []), strict=True))
    events = {e["name"]: (e["indexed"], tag) for e, tag in
              zip(spec.get("events", []), data.get("eventTags", []), strict=True)}
    if len({tag for _, tag in events.values()}) != len(events):
        raise ValueError("expected distinct event signatures")
    if len(set(errors.values())) != len(errors):
        raise ValueError("expected distinct error selectors")
    if not tags or len(set(tags)) != len(tags) or len(tags) != len(spec["methods"]):
        raise ValueError("expected distinct selectors")
    invariants = invariant_terms(spec)
    totals = [(i["sum"]["field"], fold_nat(expr(i["sum"]["total"]))) for i in spec["invariants"] if "sum" in i]
    if pack and pinned is not None:
        raise ValueError("automatic packing is not available with a pinned layout")
    if (pack or fixed) and "constructor" in data:
        raise ValueError("packing requires literal initializers")
    existing_wide = existing_wide or {}
    if not set(existing_wide) <= set(spec["scalars"]):
        raise ValueError("an earlier two-word scalar is missing")
    slots, logical, packing = allocate(spec, invariants, compact, {} if pinned is None else pinned,
                                       pack=pack, fixed=fixed, reserved=existing_wide.values())
    declared = spec.get("fields", [])
    if not set(banks) <= set(declared):
        raise ValueError("an earlier entity field is missing")
    fields = [*banks, *(name for name in declared if name not in banks)]
    methods = spec["methods"]
    wide_slots = dict(existing_wide)
    spare = iter(sorted(set(range(256)) - set(slots.values()) - set(wide_slots.values())))
    layouts = [field_layout(slots, fields, m["inputs"]) for m in methods]
    derived = auto_lanes.decoders(logical, packing)
    skip = None
    if smt is not None:
        skip = auto_guards.redundant(smt, invariants)
    # On overdraw, a static call must still fail exceptionally. Check for
    # a warm slot whose old value is already at the top of every incoming
    # stack. Otherwise emit a zero-length LOG0. Neither change can survive
    # the following REVERT. The replay proves warmth and equality on each edge.
    heads = set()
    def plan(tree, inputs, slots, entry=(), *, reuse=True):
        if isinstance(tree, Split):
            prefix, live = decision(tree, inputs, slots, derived, fast_guards, entry, reuse=reuse)
            return Branch(prefix, plan(tree.off, inputs, slots, live, reuse=reuse),
                          plan(tree.on, inputs, slots, live, reuse=reuse))
        m, needed = tree
        if needed[1]:
            schedule(m, slots, 1, invariants, 1, derived, needed, wide_slots=wide_slots, debit_heads=heads, events=events,
                     fast_guards=fast_guards, early_exits=early_exits, entry=entry, packing=packing)
        return m, needed, entry

    def leaf(m, samples):
        checks, sensitive, writes = conditions(m, invariants, skip, totals=totals if fast_guards else ())
        if samples:
            checks = auto_guards.preflight(checks, samples)
        writes, premises = resolve_writes(m, (checks, sensitive, writes), invariants, derived, packing, totals)
        reserve_limbs(writes, premises, slots, wide_slots, spare)
        if explain is not None:
            explain.transition(m, simplify_bias(checks), sensitive, writes)
        return m, (checks, sensitive, writes)

    # A getter may precede the only path that requires a high word.
    trees = []
    for m, tag in zip(methods, tags, strict=True):
        try:
            trees.append(paths(m, lambda arm: leaf(arm, failures.get(tag) if failures else None)))
        except ValueError as exc:
            if explain is None:
                raise
            raise ValueError(f"{m['name']} (0x{tag:08x}) {exc}") from exc
    if wide_slots and packing:
        raise ValueError("two-word fields need an unpacked layout")
    tests, shared = [], []
    for m, layout, tree in zip(methods, layouts, trees, strict=True):
        common = shared_debits(m, tree, layout, early_exits=early_exits) if fast_guards else None
        prefix_code, tree, entry = common or (None, tree, ())
        if common:
            heads.add(None)
        shared.append(prefix_code)
        # Preserve the shared, expensive SLOAD at the head of the stack.
        # A cheap argument in front of it forces extra shuffles on alias arms.
        tests.append(plan(tree, m["inputs"], layout, entry, reuse=not common))
    denial = b""
    if not preface and len(heads) == 1 and None not in heads:
        denial = b"\x5b" + push(next(iter(heads))) + b"\x55"
    elif heads or preface:
        denial = bytes.fromhex("5b5f5fa0")
    handlers = [[] for _ in methods]

    def body(k, denied, reject, *, narrow=False, start=0):
        screen = argument_screen(methods[k], reject)
        code, edges = screen, []
        if preface is not None:
            block, complete = preface(k, start + len(code), denied)
            code.extend(block)
            if complete:
                return bytes(code)

        def assemble(tree):
            if isinstance(tree, Branch):
                code.extend(tree.prefix)
                code.append(0x60 if narrow else 0x61)
                pos = len(code)
                code.extend(b"\x00\x57" if narrow else b"\x00\x00\x57")
                assemble(tree.off)
                edges.append((pos, len(code), None))
                code.append(0x5b)
                assemble(tree.on)
                return
            method, needed, entry = tree
            failures = []
            block = schedule(method, layouts[k], denied, invariants, reject, derived, needed, wide_slots=wide_slots,
                             failures=failures, events=events, fast_guards=fast_guards,
                             early_exits=early_exits, entry=entry, packing=packing,
                             inherited=inherited, explain=explain)
            if narrow and failures:
                block, failures = narrow_guards(block, failures)
            edges.extend((len(code) + pc, edge, why) for pc, edge, why in failures)
            code.extend(block)

        inherited = ()
        if shared[k]:
            head, inherited = shared[k](denied)
            code.extend(head)
        assemble(tests[k])
        handlers[k] = edges
        return bytes(code)

    def linked(code, mode, entries, starts):
        # Legacy EVM code fetches STOP at end of code. Drop only the final
        # unit handler's explicit STOP, never a payload or an immediate.
        tail = methods[starts.index(max(starts))]
        if (not any(handlers) and tail["output"] == "unit" and code.endswith(b"\x55\x00")
                and not any("emit" in r["clause"] for r in tail["body"])):
            code = code[:-1]
        return link_errors(Image(code, slots, mode, entries, starts, logical, packing, tuple(fields), wide=wide_slots), handlers, errors,
                           fast_guards=fast_guards)

    precheck = router == "precheck"
    filter_value = router == "value"
    filter_sizes = filter_value or router == "filtered"
    if precheck or filter_sizes:
        router = "grouped"
    if router in ("compact", "fused", "local", "grouped") or (router is None and len(tags) <= 3):
        try:
            # Per-arm CALLVALUE OR saves five gas on every selected method
            # and 3-2*n runtime bytes. Only default to it for a single arm.
            mode = router or ("local" if len(tags) == 1 else "fused")
            # Only the terminal local arm can have no argument length
            # gate. Move it there without altering the declaration order.
            arities = [len(m["inputs"]) for m in methods]
            order = sorted(range(len(tags)), key=lambda k:
                           methods[k]["mutability"] != "nonpayable" if weights is None else -weights[tags[k]])
            if mode == "local" and arities.count(0) == 1:
                last = arities.index(0)
            else:
                last = len(tags) - 1 if weights is None else order[-1]
            order.remove(last)
            # Hoist the common ABI gate. Compared with fused, this saves
            # one 7-byte test and 10 gas per nonterminal handler. The last
            # call pays the same, even when no earlier selector matched.
            uniform = (len(tags) > 1 and arities[0] > 0 and len(set(arities)) == 1
                       and all(tags) and tags[last] % 256 != 0)
            if router is None and uniform:
                mode = "grouped"

            def compact_image(narrow):
                code, entries, starts = auto_compact.make(
                    tags, arities, lambda k, d, r: body(k, d, r, narrow=narrow), denied=denial,
                    order=order+[last], fused=mode in ("fused", "local", "grouped"),
                    masked=mode == "fused" or (mode == "grouped" and uniform),
                    local=mode == "local", grouped=mode == "grouped",
                    precheck=precheck, filter_sizes=filter_sizes, filter_value=filter_value,
                    balance=balance and weights is None,
                    preload=(router is None or precheck) and not errors and not heads
                            and all(ty == "uint" for m in methods for ty in m["inputs"]),
                    relocations=(lambda k: tuple(handlers[k])) if fast_guards else None)
                return linked(code, mode, entries, starts)
            if fast_guards and (errors or any(isinstance(t, Branch) for t in tests)):
                try:
                    return compact_image(True)
                except OverflowError:
                    # A real target exceeded one byte. Recompute all PCs.
                    pass
            return compact_image(False)
        except ValueError:
            if router is not None:
                raise
    # Compare the average price of 11 + 22*k for a chain with a bucket hit.
    # Both paths check calldata length at a zero-ending selector's target.
    mode = router or ("linear" if len(tags) <= 3 else
                      bucket.choose(tags, False, sized_arms=True, max_depth=6))
    code, entries, starts = routed_image(tags, methods, mode, denial,
        lambda k, d, r, pc: body(k, d, r, start=pc), handlers if fast_guards else None)
    return linked(code, mode, entries, starts)


def argument_screen(method, reject):
    # A dirty input has priority over every user guard, even if the
    # parameter is never read. No masking or normalization is permitted.
    screen = bytearray()
    for j, ty in enumerate(method["inputs"]):
        if ty in ("address", "bool"):
            width = 160 if ty == "address" else 1
            screen.extend((0x60, 4+32*j, 0x35, 0x60, width, 0x1c, 0x60, reject, 0x57))
    return screen


def routed_image(tags, methods, mode, denial, body, handlers=None):
    """Common absolute-PC dispatcher. Each body may use its own entry address."""
    if mode == "linear" and len(tags) > 8:
        raise ValueError("short dispatcher supports up to eight selectors")
    code = bytearray(prefix(tags, [0]*len(tags), mode))
    reject = len(code) - 4 if mode == "linear" else 48
    length = len(code)
    denied = len(code)
    if denial:
        code.extend(denial + bytes.fromhex("5b5f5ffd"))
    entries, starts, seen = [], [], {}
    for k, (tag, m) in enumerate(zip(tags, methods)):
        entries.append(len(code))
        if tag % 256 == 0:
            code.extend(bytes((0x5b, 0x60, 4+32*len(m["inputs"]), 0x36, 0x10, 0x34,
                               0x17, 0x61, 0, reject, 0x57, 0x50)))
        else:
            code.extend(bytes.fromhex("5b5034"))
            if m["inputs"]:
                code.extend(bytes((0x60, 4+32*len(m["inputs"]), 0x36, 0x10, 0x17)))
            code.extend(bytes((0x60, reject, 0x57)))
        starts.append(len(code))
        code.extend(body(k, denied, reject, len(code)))
        if handlers is not None:
            edge = entries[k]
            key = (bytes(code[edge:]), tuple(handlers[k]))
            if key in seen:
                del code[edge:]
                entries[k], starts[k] = seen[key]
            else:
                seen[key] = edge, starts[k]
    code[:length] = prefix(tags, entries, mode)
    return bytes(code), entries, starts
