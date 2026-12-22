"""Generate a snapshot migration and its obligations for two validated Auto layouts."""

from auto_proof import decode_formula, render_layout
from auto_spec import quote, seq


def occupied(image):
    return set(image.slots.values()) | set(image.wide.values())


def rows(a, b):
    """Read the original snapshot even when source and target slots overlap."""
    pairs = {p.low: p for p in b.packing}
    rows = []
    for k, i in b.slots.items():
        if p := pairs.get(k):
            rows.append((i, ("packed", k, p.high, p.bits, p.bias)))
        elif k in b.wide:
            rows.extend([(i, ("low", k)), (b.wide[k], ("high", k))])
        else:
            rows.append((i, ("word", k)))
    rows.extend((i, ("clear",)) for i in occupied(a) - occupied(b))
    return sorted(rows)


def plan(a, b):
    def render(op, *args):
        return " ".join(["." + op, *(quote(v) if isinstance(v, str) else str(v) for v in args)])

    return seq(f"({i}, {render(*rhs)})" for i, rhs in rows(a, b))


def request(a, b):
    """Reconstruct the expected arguments from the plans before loading any proof."""
    return " ".join([render_layout(a.contract, a), render_layout(b.contract, b), plan(a, b)])


def materialized(a, b):
    """Virtual fields in the old layout which have a physical target."""
    return sorted(a.derived.keys() & (set(b.slots) | {p.high for p in b.packing}))


def arithmetic_hints(a, b, tactics):
    """Prove partial operations defined on every admissible old snapshot."""
    def operations(t):
        if len(t) == 3:
            yield from operations(t[1])
            yield from operations(t[2])
            if t[0] in ("sub", "div"):
                yield t

    # Formulas come from checked_image. Share obligations on repeated subtrees.
    trees = dict.fromkeys(t for k in materialized(a, b) for t in operations(a.derived[k]))
    for i, (op, left, right) in enumerate(trees):
        x, y = decode_formula(a, left), decode_formula(a, right)
        if op == "div":
            yield f"  have positive{i} : 0 < {y} := by {tactics.arithmetic}"
            yield f"  have quotientBound{i} := Nat.div_le_self {x} {y}"
        else:
            yield f"  have ordered{i} : {y} ≤ {x} := by {tactics.arithmetic}"


def proof(a, b, tactics):
    # Supply numerical word bounds for arithmetic without expanding the old
    # Valid predicate in the general proof of the target's validity.
    hints = "\n".join(f"  have bound{k} := valid {k} (by decide)\n"
                      f"  simp only [EVM.modulus,Nat.reducePow] at bound{k}" for k in sorted(occupied(a)))
    facts = "".join(line + "\n" for line in arithmetic_hints(a, b, tactics))
    return f"""def migration : Migration.Plan := {plan(a, b)}

theorem compatible : Migrates migration Earlier.spec Earlier.layout Later.spec Later.layout := by
  have checked : Migration.Checked migration Earlier.layout Later.layout := by
    unfold Migration.Checked
    {tactics.closed}
  refine ⟨checked, by unfold BankLayout; {tactics.closed}, ?_⟩
  intro s ready
  obtain ⟨⟨valid,inv⟩,zero⟩ := ready
  have retained : ∀ k ∈ Later.spec.fields, ∀ owner,
      state Later.layout (Migration.apply migration Earlier.layout s) (.field k owner) =
      if k ∈ Earlier.spec.fields then state Earlier.layout s (.field k owner) else 0 := by
    simp only [Migration.bank checked]
    simp [Earlier.spec,Later.spec,state,banks,Earlier.layout,Later.layout,List.lookup]
    repeat' constructor
    all_goals
      intro owner bound
      exact zero.fieldZero bound (by {tactics.closed}) (by {tactics.closed})
{hints}
  have start := inv
  simp [Earlier.spec,Contract.invariant,Ty.fits,Invariant.holdsAt,Expr.eval,state,Earlier.layout,
    List.lookup,bind,Option.bind,pure,EVM.modulus] at inv
{facts}  have safe : ∀ w ∈ migration, Migration.Encoding.Safe (state Earlier.layout s) w.2 := by
    simp [migration,Migration.Encoding.Safe,Migration.Encoding.eval,state,Earlier.layout,List.lookup,EVM.modulus]
    all_goals repeat' apply And.intro
    all_goals {tactics.arithmetic}
  have kept : ∀ k ∈ Later.spec.scalars ++ Later.spec.addresses,
      state Later.layout (Migration.apply migration Earlier.layout s) (.scalar k) =
      if k ∈ Earlier.spec.scalars ++ Earlier.spec.addresses then state Earlier.layout s (.scalar k) else 0 := by
    simp [Earlier.spec,Later.spec,migration,Migration.apply,Migration.Encoding.eval,
      state,Earlier.layout,Later.layout,List.lookup,EVM.modulus]
    all_goals repeat' apply And.intro
    all_goals first | omega | (congr 1 <;> omega) | {tactics.arithmetic}
  refine ⟨safe,⟨⟨Migration.valid valid safe,?_⟩,Migration.vacant checked zero⟩,kept,retained⟩
  rw [Migration.equal (d := Earlier.spec) (d' := Later.spec)
    (by unfold Migration.Declared; {tactics.closed}) (by unfold Migration.Declared; {tactics.closed})
    (by {tactics.closed}) (by {tactics.closed}) ⟨kept,retained⟩]
  first
  | exact start
  | have emptyTotal (k : String) (miss : (banks Earlier.layout).lookup k = none) :
        FieldTotal (state Earlier.layout s) k 0 := by
      simpa [FieldTotal,state,miss,empty] using FieldTotal.zero k
    simp [Earlier.spec,Later.spec,Contract.invariant,Ty.fits,Invariant.holdsAt,Expr.eval,state,
      Earlier.layout,List.lookup,bind,Option.bind,pure,EVM.modulus] at start ⊢
    all_goals repeat' apply And.intro
    all_goals first | assumption | (apply emptyTotal; rfl) | {tactics.arithmetic}
"""
