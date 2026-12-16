"""Propose conservation witnesses from changed owners, never enumerate addresses."""
from itertools import combinations

from auto_ast import expr
from auto_spec import quote, term


def value(item, state):
    target = expr(item["total"])
    if target[0] == "lit":
        return str(target[1])
    if target[0] != "scalar" or not isinstance(target[1], str):
        raise ValueError("a field sum needs a scalar or literal total")
    return f"({state} (.scalar {quote(target[1])}))"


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
  omega"""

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


def preserve(image, st, owners, extra="", *, initial=False):
    """Overwrite the candidate keys one by one with their final values.
    The last update proves the frame over *every* other owner. Repeated
    keys are legal. Each step uses the previous key's actual value.
    """
    for i, item in enumerate(image.totals):
        f = quote(item["field"])
        final = f"state layout {st}"
        why = f"(FieldTotal.zero {f})" if initial else f"sum{i}"
        prior = "empty" if initial else "state layout s"
        simp = f"{READ}, Storage.State.store, Storage.State.touch, empty, DSL.replace{extra}"
        yield f"  have conserved{i} : FieldTotal ({final}) {f} {value(item, final)} := by"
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
                for k, y in enumerate(owners[:-1]):
                    yield f"      all_goals by_cases same{k} : {y} = a"
                yield f"      all_goals simp (disch := omega) [{', '.join(mids)}, {simp}, *]"
                yield "      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
                yield "      all_goals try omega)"
            changes.append(f"diff{j}")
            why, prior = f"total{j}", dest
        yield f"    have agree : n{j} = {value(item, 'result')} := by"
        yield f"      simp (disch := omega) [{', '.join(mids)}, {simp}, *] at {' '.join(changes)} ⊢"
        yield "      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left] at *"
        yield "      all_goals omega"
        yield f"    rw [agree] at total{j}"
        yield f"    exact total{j}"
        yield f"  simp (disch := omega) [{simp}, *] at conserved{i}"
