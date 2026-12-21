"""Propose a uniqueness proof from source equations alone.

The verifier quantifies over both states. Only the Lean proof can establish
that the selected constraints suffice, independent of the bytecode witness.
"""
from functools import partial

from auto_ast import expr, invariant_terms, rules, unconditional
from auto_spec import quote, seq, term
from auto_totals import value
from property_proof import key, obligation, project


def products(tree):
    if tree[0] == "mul":
        yield tree[1], tree[2]
        yield tree[2], tree[1]
    if len(tree) == 3:
        yield from products(tree[1])
        yield from products(tree[2])


def widths(spec, holes, constraints):
    """A width comes from an entry snapshot or a fixed post-state coordinate."""
    for name, (caps, test) in constraints:
        for hole, other in products(test):
            if hole == ("arg", 0) and other[0] == "arg" and 1 <= other[1] <= len(caps):
                yield name, project(caps[other[1] - 1], {})[0]
    for tree in invariant_terms(spec):
        for hole, other in products(tree):
            if (hole[0] == "scalar" and hole[1] in holes and other[0] == "scalar"
                    and other[1] in spec["scalars"] and other[1] not in holes):
                yield hole[1], f"(b {key(other[1])})"


def variable(name):
    if isinstance(name, str):
        return key(name)
    _, field, owner = name
    return f"(.field {quote(field)} {project(owner, {})[0]})"


def relevant(tree, names):
    if tree[0] == "scalar":
        return tree[1] in names
    return len(tree) == 3 and any(relevant(t, names) for t in tree[1:])


def conserved(spec, holes):
    """Compare the two totals by replacing a single owner's balance.

    The frame fixes every other key. Two names that alias count only once.
    When the whole field agrees, pick key 0 and cancel both copies. This also
    pins a scalar total inferred from a collection of explicit debits.
    """
    fields = {}
    for name in holes:
        if isinstance(name, tuple):
            _, field, owner = name
            if field in fields:
                raise ValueError(f"unresolved uniqueness for two unknown owners of {field}")
            fields[field] = project(owner, {})[0]
    seen = set()
    for i, item in enumerate(spec["invariants"]):
        if "sum" not in item:
            continue
        field, total = item["sum"]["field"], expr(item["sum"]["total"])
        if field not in fields and not relevant(total, holes):
            continue
        addr = fields.get(field, "0")
        seen.add(field)
        a, b = (value(item["sum"], state) for state in ("a", "b"))
        cell = f"(.field {quote(field)} {addr})"
        yield f"""    have delta{i} : {b} + a {cell} = {a} + b {cell} := by
      have mem : Invariant.sum {quote(field)} {term(total)} ∈ spec.invariants := by simp [spec]
      obtain ⟨x,xa,ta⟩ := ia.2 _ mem
      obtain ⟨y,yb,tb⟩ := ib.2 _ mem
      obtain ⟨_,changed,diff⟩ := ta.update (b := b) (owner := {addr})
        (fun j off => (ea.agree eb (by simp [Ne.symm off])).symm)
      rw [changed.unique tb] at diff
      simp [Expr.eval,bind,Option.bind,pure] at xa yb
      subst x y
      exact diff"""
        if field not in fields:
            yield f"    have fixed{i} := same (.field {quote(field)} 0) (by simp)"
    missing = fields.keys() - seen
    if missing:
        raise ValueError("unresolved uniqueness without a conserved total for " + ", ".join(sorted(missing)))


def solve(spec, tactics, holes, constraints):
    yield "  · intro a b ia ib ea eb"
    if not holes:
        yield "    exact funext fun k => ea.agree eb (by simp)"
        return
    vals = seq(map(variable, holes))
    yield f"""    have same : ∀ k, k ∉ ({vals} : List Key) → a k = b k := by
      intro k h
      exact ea.agree eb (by simpa using h)"""
    yield from conserved(spec, holes)
    known = [v for v in spec["scalars"] if v not in holes]
    for i, name in enumerate(known):
        yield f"    have k{i} := same {key(name)} (by simp)"
    scoped = list(dict.fromkeys(k for k, _ in constraints))
    facts = []
    if set(holes) - set(scoped):
        yield "    simp [spec,Contract.invariant,Invariant.holdsAt,Expr.eval,bind,Option.bind,pure] at ia ib"
        if known:
            fixed = ", ".join(f"k{i}" for i in range(len(known)))
            yield f"    try simp only [{fixed}] at ia"
        facts.extend(["ia", "ib"])
    for i, name in enumerate(scoped):
        yield f"""    have la{i} := ea {key(name)}
    have lb{i} := eb {key(name)}
    simp [equation, Update.target, Equation.holds, Expr.eval,bind,Option.bind,pure,
      -Prod.forall,List.forall_mem_cons] at la{i} lb{i}"""
        facts.extend([f"la{i}", f"lb{i}"])
    factors = dict.fromkeys(widths(spec, holes, constraints))
    if factors:
        # Distinct names such as a stored width and a reserve can denote
        # the same value after the transition. Recover this from the equations.
        if "ia" in facts:
            for i, name in enumerate(known):
                yield f"""    have e{i} := eb {key(name)}
    simp [equation, Update.target, Equation.holds] at e{i}"""
        for i, (name, width) in enumerate(factors):
            yield f"    have gap{i} := gap (a {key(name)}) (b {key(name)}) {width}"
            facts.append(f"gap{i}")
        yield ("    try simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm] at "
               + " ".join(facts))
    yield f"""    funext k
    by_cases h : k ∈ ({vals} : List Key)
    · simp at h
      rcases h with {" | ".join("rfl" for _ in holes)}
      all_goals {tactics.arithmetic}
    · exact same k h"""


def certificate(spec, ctor, tactics):
    yield "namespace UniqueState\nopen DSL.Property"
    yield "def initEntry : Method := " + ("ctor" if ctor else "spec.initializer")
    resolve = partial(solve, spec, tactics)
    for j, m in [(None, ctor or dict(body=spec["creation"])), *enumerate(spec["methods"])]:
        if any(op == "unknown" for op, _, _ in rules(unconditional(m["body"]))):
            yield from obligation(j, m, spec["scalars"], tactics, resolve=resolve)
        else:
            label = j if j is not None else "Init"
            entry = f"m{j}" if j is not None else "initEntry"
            yield f"theorem solved{label} : DSL.Method.Determined spec {entry} := explicitResult rfl"
    cases = ["Init", *range(len(spec["methods"]))]
    yield """theorem determined : DSL.Contract.Determined spec initEntry := by
  intro m mem
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with """ + " | ".join("rfl" for _ in cases)
    for i in cases:
        yield f"  · exact solved{i}"
    yield "end UniqueState"
