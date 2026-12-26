"""Fields that a contract stores although no result, event, condition or call of it depends on them.

A call that writes such a field pays about 5,000 gas for it, or 22,100 if it was zero. The build says so and refuses nothing. Mostly an
invariant speaks about the field, such as `sum(deposits) == held`. Then the field is there for this rule, and the rule can
be what the author wants to have proved. Only a field that no invariant mentions either serves nothing.

The search begins with all that a caller or another contract can see, and adds the fields on which the values of the fields
found so far depend. What it cannot follow counts as seen, such as a number that a method gives a name. So it may miss a
field, but it names none that matters. Two things do not count: the limit of the type of a field, at which a method refuses,
and that anybody can read the storage of a contract from outside. The build doesn't know the statements of a project, so it
also names a field that only a statement mentions.

The idea to begin with the effects and to repeat until nothing changes is from backend/core/demand.py in the branch
codex/compiler (821cfe017), which removes writes from a program.
"""


def tables(e):
    """The fields that an expression reads."""
    if isinstance(e, dict):
        return set().union(*map(tables, e.values()))
    if not isinstance(e, list):
        return set()
    return ({e[1]} if e[:1] == ["read"] else set()).union(*map(tables, e))


def steps(body, whole=True):
    """All steps of a body, each with the answer whether it stands outside of every branch."""
    for step in body:
        yield step, whole
        for part in ("yes", "no", "body"):
            yield from steps(step.get(part, ()), whole and part == "body")


def seen(body):
    """The fields that the steps read, apart from what is written into other fields."""
    out = set()
    for step in body:
        if step["op"] != "write":
            out |= tables({k: v for k, v in step.items() if k not in ("yes", "no", "body")})
        for part in ("yes", "no", "body"):
            out |= seen(step.get(part, ()))
    return out


def mentioned(rule):
    """The fields that a rule speaks about."""
    return tables(rule[1:]) | ({rule[1]} if rule[0] == "sum" else set())


def unobserved(host, reasons, computed=(), kept={}):
    """Rows of a field and the lines of the rules that mention it. The fields in `computed` have no slot. `reasons` has
    (method, line) for every condition of a write that no proof has excluded: a debit that may not be covered, a difference
    below zero, or an unknown without a solution. `kept` has the fields whose slot serves only to refuse a write at the limit
    of their type, each with the line of such a write."""
    methods = host["methods"] + [host["receive"]] * bool(host["receive"])
    rules = [(i["line"], mentioned(i["rule"])) for i in host["invariants"]]
    found, needs = set(), {s["table"]: set() for s, _ in steps(host["constructor"]["body"]) if s["op"] == "write"}
    for m in methods:
        found |= seen(m["body"])
        own = [(s, whole) for s, whole in steps(m["body"]) if s["op"] == "write"]
        # The method gives these a new value that does not depend on the old one. While another contract runs, a further call can
        # give them yet another one, and after a call the rest of the method sees what is stored.
        plain = not any(s["op"] in ("call", "send", "create") or s["op"] == "return" and not whole for s, whole in steps(m["body"]))
        fresh = {w["table"]: tables(w["change"][1:]) for w, whole in own if plain and whole and w["change"][0] == "set" and not w["keys"]}
        for w, _ in own:
            table, change = w["table"], w["change"]
            reads = tables(change[1:]) | tables(w["keys"])
            if change[0] == "solve":
                tied = set().union(*(r for _, r in rules if table in r)) - {table}
                reads |= (tied - fresh.keys()).union(*(fresh[t] for t in tied & fresh.keys()))
            if (m["signature"], w["line"]) in reasons:
                found |= reads | {table}
            needs.setdefault(table, set()).update(reads)
    while more := set().union(*(needs.get(t, set()) for t in found)) - found:
        found |= more
    stored = [t["name"] for t in host["tables"] if t["name"] in needs and t["name"] not in found and t["name"] not in computed]
    return [dict(contract=host["name"], table=t, rules=[dict(line=line) for line, names in rules if t in names],
                 limit=dict(line=kept[t]) if t in kept else None) for t in stored]


def place(at):
    return f"{at['file']}, line {at['line']}" if at.get("file") else f"line {at['line']}"


def sentences(row):
    """What the author reads. The lines are those of the source, with the file if it is not the main one."""
    yield f"No result, event, condition or call of this contract depends on `{row['table']}`."
    if row["rules"]:
        places = [*map(place, row["rules"])]
        yield f"It is stored only for the invariant{'s' * (len(places) > 1)} in {' and '.join([', '.join(places[:-1])] * (len(places) > 1) + places[-1:])}."
    else:
        yield "No invariant mentions it either."
    if row.get("limit"):
        yield (f"It has a slot because {place(row['limit'])} has to fail when the new value exceeds the type, and only the stored value "
               "shows that. A `UInt` has no such limit.")
    yield "A call that writes it pays about 5,000 gas for that, or 22,100 if the field was zero."
