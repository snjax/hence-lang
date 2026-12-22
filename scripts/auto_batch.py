"""Emit a constructor for a fixed ABI and arbitrary runtime argument values."""
from functools import cache

from auto_ast import constructor_rules
from auto_spec import quote, seq


def distinct(data):
    """Keep ordered, explicit pair checks. Never infer a new rejection."""
    ctor = data["constructor"]

    def ty(index):
        return "address" if index is None else ctor["inputs"][index]

    written = False
    pairs = []
    for op, reason, test in constructor_rules(ctor["body"]):
        if op in ("assign", "credit"):
            written = True
        if op != "require":
            continue
        if (written or reason is not None or test[0] != "ne" or
                any(x[0] not in ("arg", "sender") for x in test[1:])):
            raise ValueError("expected require comparing constructor inputs or msg.sender before writes")
        a, b = test[1][1], test[2][1]
        if a == b or ty(a) != ty(b):
            raise ValueError("expected distinct constructor sources of the same type")
        # Repeating a bare guard before writes is unobservable.
        if (a, b) not in pairs and (b, a) not in pairs:
            pairs.append((a, b))
    return pairs


def may_overflow(terms, separated):
    """Can mutually compatible owners contribute a full word or more?"""
    limit = 2**256
    weights = {}
    for owner, kind, n in terms:
        # Include the full ABI range for amounts supplied at deployment.
        weights[owner] = weights.get(owner, 0) + (n if kind == "lit" else limit - 1)
    if sum(weights.values()) < limit:
        return False

    # The most recent owner can overlap with several prior owners that
    # cannot all coincide. For each conflicting pair, at least one endpoint
    # must be absent. Memoize the possible groups, not their permutations.
    @cache
    def search(group):
        if sum(weights[i] for i in group) < limit:
            return False
        for pair in separated:
            if pair <= group:
                return any(search(group - {i}) for i in pair)
        return True

    return search(frozenset(weights))


def schedule(data):
    """Record earlier contributions that may be addressed to the same owner."""
    ctor = data["constructor"]
    spec = data["ast"]["contract"]
    types = ctor["inputs"]
    if not types or any(t not in ("uint", "address") for t in types):
        raise ValueError("constructor parameters must be UInt or address")

    def address(x):
        return x == ("sender", None) or (x[0] == "arg" and types[x[1]] == "address")

    seen, banks = set(), {}
    separated = {frozenset(pair) for pair in distinct(data)}
    for op, name, x in constructor_rules(ctor["body"]):
        if op == "require" or op == "check" and address(x):
            continue
        field_credit = op == "credit" and isinstance(name, tuple)
        if (op != "assign" and not field_credit or x[0] not in ("arg", "sender", "lit", "addr")
                or not field_credit and name in seen):
            raise ValueError("expected a constructor assignment or a field credit")
        kind, n = x
        prior = []
        ty = types[n] if kind == "arg" else "uint" if kind == "lit" else "address"
        if isinstance(name, tuple):
            _, field, owner = name
            if not address(owner) or field not in spec["fields"] or ty != "uint":
                raise ValueError("expected an address owner and a UInt source for the field")
            previous = banks.setdefault(field, [])
            for who, action, k, v in previous:
                if frozenset((owner[1], who)) in separated:
                    continue
                if op == action == "assign":
                    raise ValueError("constructor assignments may alias the same field")
                prior.append((who, k, v))
            # A word must fit each possible key. Lean independently checks
            # the exact Nat equations after evaluating all address guards.
            if may_overflow([*prior, (owner[1], kind, n)], separated):
                raise ValueError("constructor field total may exceed one word")
            previous.append((owner[1], op, kind, n))
        elif name not in spec["scalars" if ty == "uint" else "addresses"]:
            raise ValueError("constructor assignment has the wrong type")
        if kind in ("lit", "addr") and n >= 2**(256 if ty == "uint" else 160):
            raise ValueError("constructor literal out of range")
        if op == "assign":
            seen.add(name)
        yield op, name, kind, n, prior


def assignments(data):
    for _, name, kind, n, _ in schedule(data):
        yield name, kind, n


def creation(data, image):
    # Keep the candidate emitter outside the certificate replay import path.
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    try:
        from backend import constructor
    finally:
        sys.path.pop(0)
    fixed, fields, credits = [], [], []
    for op, name, kind, n, _ in schedule(data):
        if isinstance(name, tuple):
            if op == "credit":
                credits.append(len(fields))
            fields.append((image.banks.index(name[1]) + 1, kind, n, name[2][1]))
        else:
            fixed.append((image.slots[name], kind, n))
    return constructor.creation(image.runtime, data["constructor"]["inputs"], fixed, fields=fields,
                                credits=credits, distinct=distinct(data))


BINDINGS = ("bindings, Batch.Schedule.atSender, Batch.FieldBinding.resolve, Batch.FieldBinding.amount, "
            "Batch.Credits.value, Batch.Source.value, EVM.flag, modulus")


def equations(image, *, batch, field_owners=None):
    """Resolve all field writes and prove the frame for every other owner."""
    if image.banks:
        # auto_proof dispatches to this module via auto_parameter. Reuse the
        # runtime key split without relying on the fixed Genesis assignments.
        from auto_proof import field_equations
        simplify = ", empty, slot, Deployment.initial"
        if batch:
            simplify += f", Batch.apply, {BINDINGS}"
        yield "  · unfold DSL.Equations"
        yield from field_equations(image, "    ", simplify, field_owners=field_owners)
        return
    yield """  · apply namedEquations (l := layout) rfl
    · simp [layout, Update.target]
    · intros; rfl
    · simp [layout, state, List.lookup, equation, Equation.holds, Update.target, empty,"""
    if batch:
        yield f"""        Batch.apply, {BINDINGS}, Storage.State.store, slot,
        Deployment.initial, Storage.State.touch]"""
    else:
        yield "        Storage.State.store, slot, Deployment.initial, Storage.State.touch]"


def argument_bounds(arity):
    """Expose an arbitrary accepted ABI tuple for the symbolic store proof."""
    yield f"  have arity : args.length = {arity} := (eq_of_beq (Bool.and_eq_true_iff.mp accepts).1).symm"
    for i in range(arity):
        yield f"""  rcases args with _ | ⟨x{i},args⟩
  · simp at arity"""
    yield """  have rest : args = [] := by simpa using arity
  subst args
  have bounds := accepts
  simp [ctor, Batch.clean, Signature.accepts, Ty.fits] at bounds"""


def operand(index):
    return ".caller" if index is None else f".arg {index}"


def value_name(index):
    return "sender" if index is None else f"x{index}"


def passed_guards(pairs):
    if not pairs:
        return
    yield "  simp [bindings, Batch.Pairwise.clean, Batch.Source.value, bne_iff_ne] at passed"
    if len(pairs) == 1:
        yield "  have pair0 := passed"
    else:
        names = ", ".join(f"pair{i}" for i in range(len(pairs)))
        yield f"  obtain ⟨{names}⟩ := passed"
    for i in range(len(pairs)):
        yield f"  have revPair{i} := Ne.symm pair{i}"


def rejected(pairs, arity, args, closed):
    """Check source failure at the first failed guard, without enumerating subsets."""
    yield "  · intro sender args valid accepts denied"
    if not pairs:
        yield "    simp [bindings, Batch.Pairwise.clean, Batch.Source.value] at denied"
        return
    yield from ("  " + line for step in argument_bounds(arity) for line in step.splitlines())
    yield f"""    refine ⟨dispatch.valid, by {closed}, decide_eq_true valid, accepts,
      {{result := .failure .empty}}, ?_,rfl,rfl⟩
    change ctor.execute {{args := {args}, sender := sender}} [] = some _
    simp only [Method.execute, accepts]"""
    for i, (a, b) in enumerate(pairs):
        yield f"""    by_cases same{i} : {value_name(a)} = {value_name(b)}
    · simp [ctor, DSL.Frame.step, DSL.Frame.apply, DSL.Frame.fail, Failure.fromNotice,
        enabled, Expr.eval, DSL.Frame.close, List.foldlM, bind, Option.bind, pure, *] <;> rfl
    have revPair{i} := Ne.symm same{i}"""
    yield "    simp [bindings, Batch.Pairwise.clean, Batch.Source.value, bne_iff_ne, *] at denied"


def certificate(data, image, init, *, closed="decide +kernel", indexed=False):
    bindings, fields, updates, addresses, field_owners = [], [], [], [], {}
    arity = len(data["constructor"]["inputs"])
    args = seq(f"x{i}" for i in range(arity))
    pairs = distinct(data)
    comparisons = seq(f"({operand(a)}, {operand(b)})" for a, b in pairs)
    aliases = []
    folded = False
    for op, name, kind, n, prior in schedule(data):
        if kind == "arg":
            src, value = f".arg {n}", f"x{n}"
        elif kind == "sender":
            src, value = ".caller", "sender"
        else:
            src, value = f".lit {n}", str(n)
        if isinstance(name, tuple):
            tag = image.banks.index(name[1]) + 1
            index = name[2][1]
            owner, addr = operand(index), value_name(index)
            owners = field_owners.setdefault(name[1], [])
            if addr not in owners:
                owners.append(addr)
            terms = []
            if prior:
                folded = True
            for who, k, v in prior:
                prev = f".arg {v}" if k == "arg" else f".lit {v}"
                terms.append(f"({operand(who)}, {prev})")
                if who != index and (who, index) not in aliases and (index, who) not in aliases:
                    aliases.append((who, index))
            fields.append(f"⟨{tag}, {owner}, {src}, {seq(terms)}⟩")
            updates.append(f".{op} (.field {quote(name[1])} {addr}) {value}")
            addresses.append(f"  have bank{tag}_{len(fields)} : Genesis.Endow.key {addr} {tag} = {tag << 160} + {addr} := "
                             f"Genesis.Endow.address (by omega) (by {closed})")
        else:
            bindings.append(f"⟨{image.slots[name]}, {src}⟩")
            updates.append(f".assign (.scalar {quote(name)}) {value}")
    claim = " (Routed spec layout code post)" if indexed else ""
    name = "constructed" if indexed else "verified"
    yield f"""def creation : Bytes := {seq(init)}
def bindings : Batch.Schedule := ⟨{seq(bindings)}, {seq(fields)}, {comparisons}⟩
theorem {name} : Constructed source spec ctor layout bindings creation code{claim} := by
  have safe : bindings.safe ctor.inputs := by
    intro sender args valid accepts passed"""
    if fields:
        yield from ("  " + line for step in argument_bounds(arity) for line in step.splitlines())
        yield from ("  " + eq for eq in passed_guards(pairs))
        yield from ("  " + eq for eq in addresses)
        yield "    constructor"
        yield "    · intro addr access"
        if folded:
            yield from split_owners(aliases, "      ")
            yield f"""      all_goals simp [-Nat.reduceEqDiff, {BINDINGS}, Batch.apply, Storage.State.store,
        Storage.refundDelta, Deployment.initial, Storage.State.touch, *]
      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]
      all_goals try omega"""
        else:
            yield "      apply Batch.refund _ (fun _ _ => rfl)"
            yield f"      simp [-Nat.reduceEqDiff, {BINDINGS}, *] <;> omega"
        yield f"    · simp [{BINDINGS}] <;> omega"
    else:
        yield f"""    constructor
    · intro addr access
      exact Batch.refund (by change (bindings.fixed.map Batch.Binding.key).Nodup; {closed}) (fun _ _ => rfl)
    · simp [bindings]"""
    yield f"""  refine ⟨parsed, by {closed}, Batch.run (by {closed}) safe,
    ?_, ?_, runtime, safe, by {closed}, by {closed}⟩"""
    yield from rejected(pairs, arity, args, closed)
    yield "  intro sender addr access args valid accepts passed"
    yield from argument_bounds(arity)
    yield from passed_guards(pairs)
    yield "  dsimp only"
    yield from addresses
    yield from split_owners(aliases, "  ")
    if aliases:
        yield "  all_goals ("
    lines = initialized(image, args, field_owners, updates, fields, closed)
    for line in lines:
        yield ("  " if aliases else "") + line.replace("\n", "\n  " if aliases else "\n")
    if aliases:
        yield "  )"
    if indexed:
        yield f"""theorem verified :
    IR.Auto.Relation.Installed source spec ctor layout relationName capacity bindings creation code :=
  IR.Auto.Relation.install constructed rfl (by {closed}) confinedLayout"""
    yield "\n#print axioms verified"


def split_owners(aliases, indent):
    for i, (first, second) in enumerate(aliases):
        yield f"{indent}all_goals by_cases joined{i} : {value_name(first)} = {value_name(second)}"
        yield f"{indent}all_goals try have apart{i} := Ne.symm joined{i}"
        if i:
            yield f"{indent}all_goals try omega"


def initialized(image, args, field_owners, updates, fields, closed):
    state = f"(Batch.apply sender {args} (bindings.atSender sender {args}) (Deployment.initial addr access))"
    if image.totals:
        import auto_totals
        extra = f", Batch.apply, {BINDINGS}, slot, Deployment.initial"
        yield from auto_totals.preserve(image, state, [], extra, initial=True, field_owners=field_owners)
    close = (", DSL.Frame.close, underfunded, Equation.underfunded, equation, Update.target,"
             " Method.outputValue, Expr.output, Ty.fits" if fields else "")
    yield f"""  have good : Good spec layout {state} := by
    constructor
    · apply Batch.valid (by simp [Storage.State.Valid, Deployment.initial, modulus])
      simp [{BINDINGS}, *] <;> omega
    · simp [spec, Contract.invariant, Ty.fits, Invariant.holdsAt, Expr.eval, state, layout,
        slot, List.lookup, Batch.apply, {BINDINGS}, Storage.State.store,
        Storage.State.touch, Deployment.initial, bind, Option.bind, pure, *]
      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]
      all_goals (repeat' apply And.intro) <;> first | assumption | omega
  refine ⟨⟨dispatch.valid, by {closed}, decide_eq_true valid, accepts,
    {{result := .success 0, updates := {seq(updates)}}},
    ?_,rfl,?_,good.2⟩,good⟩
  · change ctor.execute {{args := {args}, sender := sender}} [] = some _
    simp only [Method.execute, accepts]
    simp [ctor, DSL.Frame.step, DSL.Frame.apply, enabled, Change.update, Expr.key, Expr.eval,
      List.foldlM, bind, Option.bind, pure{close}, *] <;> rfl"""
    yield from equations(image, batch=True, field_owners=field_owners)
