"""Fields that need no storage, since an invariant gives their value in terms of others.

`free + reserved + fees == 10000` determines each of the three from the other two. A contract without a slot for
`fees` computes 10000 - (free + reserved) where it reads the field, and writes one word less in every method that
changes it. The checks of a write stay: the specification refuses a value outside the type, stored or not.

The certificate accepts a field without a place only under the rule here, see `Package.computed` in
Hence/Core/Exec/Goal.lean. Its prover finds the equation on its own. A mistake here gives no wrong certificate.
"""
from .evm import MAX


def tables_of(e):
    """All tables that an expression reads, with repetitions."""
    if not isinstance(e, list):
        return []
    return ([e[1]] if e[:1] == ["read"] else []) + [t for x in e for t in tables_of(x)]


def signed(e, plus, out):
    """The parts of a sum with their signs."""
    if isinstance(e, list) and e[0] in ("add", "sub"):
        signed(e[1], plus, out)
        signed(e[2], plus == (e[0] == "add"), out)
    else:
        out.append((plus, e))
    return out


def most(e, bounds):
    """The largest value of an expression over tables without keys. None if it is not of this form or not known."""
    if isinstance(e, int):
        return e
    if e[0] == "read":
        return bounds.get(e[1])
    if e[0] not in ("add", "sub", "mul", "div", "mod"):
        return None
    a, b = most(e[1], bounds), most(e[2], bounds)
    if a is None or b is None:
        return None
    return {"add": a+b, "mul": a*b, "mod": min(a, b)}.get(e[0], a)


def equations(spec):
    """Both sides of every equation that is an invariant or a part of one, each as a list of parts, without any difference."""
    from .stock import Stock
    for i in spec["invariants"]:
        for c in Stock.conjuncts(i["rule"][1]) if i["rule"][0] == "holds" else ():
            if isinstance(c, list) and c[0] == "eq":
                parts = signed(c[2], False, signed(c[1], True, []))
                yield [e for s, e in parts if s], [e for s, e in parts if not s]


def limits(spec, gone):
    """The largest value of every number in a table without keys, as far as types and invariants say."""
    from .stock import Stock, bound_of
    from .texts import is_text
    out = {t["name"]: MAX if bound_of(t["value"]) is None else bound_of(t["value"]) for t in spec["tables"]
           if not t["keys"] and not is_text(t["value"]) and t["name"] not in gone}

    def lower(e, top):
        if isinstance(e, list) and e[0] == "read" and e[1] in out:
            out[e[1]] = min(out[e[1]], top)
    for i in spec["invariants"]:
        for c in Stock.conjuncts(i["rule"][1]) if i["rule"][0] == "holds" else ():
            if isinstance(c, list) and c[0] in ("le", "lt") and isinstance(c[2], int):
                lower(c[1], max(0, c[2]-(c[0] == "lt")))
    # No part of one side exceeds the other side. Every equation may bound a field of the next.
    sides = [x for a, b in equations(spec) for x in ((a, b), (b, a))]
    for _ in sides:
        for one, other in sides:
            tops = [most(e, out) for e in other]
            if None not in tops:
                for e in one:
                    lower(e, sum(tops))
    return out


def unknown(x):
    """The fields that some method leaves to the invariants, as in `fees = ?`."""
    if isinstance(x, dict):
        own = {x["table"]} if x.get("op") == "write" and x["change"][0] == "solve" else set()
        return own.union(*map(unknown, x.values()))
    return set().union(*map(unknown, x)) if isinstance(x, list) else set()


def candidates(spec, gone):
    """Triples of a field and two lists: it is the sum of the first minus the sum of the second in every valid state.

    Neither sum exceeds a word. The fields in `gone` have no slot already. Nothing else may depend on them, and what
    they depend on keeps its slot. Fields that the source itself leaves to the invariants come first, because the
    first one wins if the estimate finds no difference.
    """
    open_ = unknown(spec["methods"])
    return sorted(offers(spec, gone), key=lambda x: x[0] not in open_)


def offers(spec, gone):
    bounds, used = limits(spec, gone), {t for sums in gone.values() for t in tables_of(list(sums))}
    for a, b in equations(spec):
        for one, other in (a, b), (b, a):
            for e in one:
                if not isinstance(e, list) or e[0] != "read" or e[1] not in bounds or (
                        e[1] in used or tables_of([*a, *b]).count(e[1]) > 1):
                    continue
                same = [x for x in one if x is not e]
                tops = [most(x, bounds) for x in [*same, *other]]
                if None not in tops and sum(tops[len(same):]) <= MAX:
                    yield e[1], other, same
