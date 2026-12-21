"""Propose conservation witnesses from changed owners, never enumerate addresses."""
from itertools import combinations

from auto_ast import expr, fold_nat
from auto_spec import quote, term


def value(item, state):
    def visit(tree):
        op, x, *args = tree
        if op == "lit":
            return str(x)
        if op == "scalar" and isinstance(x, str):
            return f"({state} (.scalar {quote(x)}))"
        if op in ("add", "mul"):
            symbol = "+" if op == "add" else "*"
            return f"({visit(x)} {symbol} {visit(args[0])})"
        raise ValueError("expected literals, scalars, addition or multiplication in the field total")
    return visit(fold_nat(expr(item["total"])))


# Keep this rule independent of storage and of the contract. It is checked
# once per generated module. Equal owners cannot be counted twice.
PAIR = """private theorem pairBound {s : DSL.State} {f : String} {n : Nat}
    (h : FieldTotal s f n) (x y : Nat) :
    x = y ∨ s (.field f x) + s (.field f y) ≤ n := by
  by_cases same : x = y
  · exact .inl same
  right
  obtain ⟨_,post,eq⟩ := FieldTotal.update (owner := x)
    (b := DSL.replace s (.field f x) 0) h (by intro i ne; simp [DSL.replace,ne])
  have bound := post.bound y
  simp [DSL.replace,same] at eq bound
  omega

private theorem inferredBase {lo n credit : Nat} (h : lo + credit ≤ n) :
    ∃ v, lo ≤ v ∧ n = v + credit :=
  ⟨n-credit, by omega, by omega⟩"""

READ = "-Nat.reduceEqDiff, state, layout, banks, List.filterMap, List.lookup"


def entry(image, owners):
    for i, item in enumerate(image.totals):
        f = quote(item["field"])
        target = term(expr(item["total"]))
        yield f"  have sum{i} := good.2.2 (.sum {f} {target}) (by simp [spec])"
        yield f"  simp [Invariant.holdsAt, Expr.eval, bind, Option.bind, pure] at sum{i}"
        facts = []
        for j, x in enumerate(owners):
            facts.append(f"limit{i}_{j}")
            yield f"  have {facts[-1]} := sum{i}.bound {x}"
        for j, (x, y) in enumerate(combinations(owners, 2)):
            facts.append(f"pair{i}_{j}")
            yield f"  have {facts[-1]} := pairBound sum{i} {x} {y}"
        yield f"  simp [{READ}, *] at {' '.join(facts)}"


def preserve(image, st, candidates, extra="", *, initial=False, field_owners=None,
             readonly=False):
    """Overwrite the candidate keys one by one with their final values.
    The last update proves the frame over *every* other owner. Repeated
    keys are legal. Each step uses the previous key's actual value.

    The owner map narrows the candidate set per field. Omitted fields
    still need a proof for every owner and for the entire total expression.
    """
    for i, item in enumerate(image.totals):
        f = quote(item["field"])
        final = f"state layout {st}"
        why = f"(FieldTotal.zero {f})" if initial else f"sum{i}"
        prior = "empty" if initial else "state layout s"
        simp = f"{READ}, Storage.State.store, Storage.State.touch, empty, DSL.replace{extra}"
        yield f"  have conserved{i} : FieldTotal ({final}) {f} {value(item, final)} := by"
        owners = candidates
        if field_owners is not None:
            owners = field_owners.get(item["field"], ())
            if isinstance(owners, str):
                owners = [owners]
        if readonly or not owners:
            if readonly:
                # A warm-slot read does not affect any field or scalar projection.
                yield f"    exact {why}"
            else:
                yield from frame(item, final, f, prior, why, simp, initial)
            yield from normalize(i, simp)
            continue
        yield f"    let result := {final}"
        mids, changes = ["result"], []
        for j, x in enumerate(owners):
            last = j == len(owners) - 1
            dest = "result" if last else f"partialState{j}"
            if not last:
                yield f"    let {dest} := DSL.replace ({prior}) (.field {f} {x}) (result (.field {f} {x}))"
                mids.append(dest)
            yield f"    obtain ⟨n{j},total{j},diff{j}⟩ := FieldTotal.update (owner := {x}) (b := {dest}) {why} (by"
            yield "      intro a apart"
            if not last:
                yield f"      simp [{dest}, DSL.replace, apart])"
            else:
                yield "      by_cases within : a < 2^160"
                if initial and owners[:-1]:
                    # Close the matching arm by substitution. Avoid comparisons
                    # between large balances before resolving the account key.
                    cases = "skip"
                    for k, y in reversed(list(enumerate(owners[:-1]))):
                        cases = (f"(by_cases same{k} : {y} = a <;> first | "
                                 f"(have revSame{k} := Ne.symm same{k}; {cases}) | subst a)")
                    yield f"      all_goals {cases}"
                else:
                    for k, y in enumerate(owners[:-1]):
                        yield f"      all_goals by_cases same{k} : {y} = a"
                yield f"      all_goals simp [{', '.join(mids)}, {simp}, *]"
                yield "      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
                yield "      all_goals try omega)"
            changes.append(f"diff{j}")
            why, prior = f"total{j}", dest
        yield f"    have agree : n{j} = {value(item, 'result')} := by"
        # Normalize all path assumptions together with the final writes.
        # Rewriting only diff can leave an equivalent debit at another key,
        # and omega sees two unrelated reads of the same balance.
        for owner in owners:
            if owner.startswith("param"):
                yield f"      try subst {owner}"
        yield f"      simp [{', '.join(mids)}, {simp}, *] at {' '.join(changes)} ⊢"
        yield f"      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left] at {' '.join(changes)} ⊢"
        yield "      all_goals omega"
        yield f"    rw [agree] at total{j}"
        yield f"    exact total{j}"
        yield from normalize(i, simp)


def normalize(i, simp):
    yield f"  simp [{simp}, *] at conserved{i}"
    yield f"  try simp (disch := omega) only [ite_eq_right, ite_eq_left] at conserved{i}"


def frame(item, final, f, prior, why, simp, initial):
    """Reuse the support after checking the field at every address and the
    total expression separately. A scalar-only write can change the latter.
    """
    yield f"    let result := {final}"
    yield f"    have frame : ∀ a, result (.field {f} a) = {prior} (.field {f} a) := by"
    yield "      intro a"
    yield "      by_cases within : a < 2^160"
    yield f"      all_goals simp [result, {simp}, *]"
    yield "      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
    yield "      all_goals try simp only [ite_eq_right_iff, ite_eq_left_iff]"
    yield "      all_goals try (intro same; rw [same])"
    yield "      all_goals omega"
    old = "0" if initial else value(item, prior)
    yield f"    have unchanged : {value(item, 'result')} = {old} := by"
    yield f"      simp [result, {simp}, *]"
    yield "      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
    yield "      all_goals omega"
    yield f"    change FieldTotal result {f} {value(item, 'result')}"
    yield f"    simpa only [FieldTotal, frame, unchanged] using {why}"
