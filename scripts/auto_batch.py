"""Emit a constructor for a fixed ABI and arbitrary runtime argument values."""
from auto_ast import rules
from auto_spec import quote, seq


def distinct(data):
    """Keep ordered, explicit pair checks. Never infer a new rejection."""
    ctor = data["constructor"]

    def ty(index):
        return "address" if index is None else ctor["inputs"][index]

    written = False
    pairs = []
    for op, reason, test in rules(ctor["body"]):
        if op == "assign":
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


def assignments(data):
    """The same argument may initialize many fields, each key is written once."""
    ctor = data["constructor"]
    spec = data["ast"]["contract"]
    types = ctor["inputs"]
    if not types or any(t not in ("uint", "address") for t in types):
        raise ValueError("constructor parameters must be Nat or address")

    def address(x):
        return x == ("sender", None) or (x[0] == "arg" and types[x[1]] == "address")

    seen, banks = set(), {}
    separated = {frozenset(pair) for pair in distinct(data)}
    for op, name, x in rules(ctor["body"]):
        if op == "require" or op == "check" and address(x):
            continue
        if op != "assign" or x[0] not in ("arg", "sender", "lit", "addr") or name in seen:
            raise ValueError("expected one constructor assignment per initialized field")
        kind, n = x
        ty = types[n] if kind == "arg" else "uint" if kind == "lit" else "address"
        if isinstance(name, tuple):
            _, field, owner = name
            if not address(owner) or field not in spec["fields"] or ty != "uint":
                raise ValueError("expected an address owner and a Nat source for the field")
            # No implicit last-write-wins: different address arguments may
            # coincide and two assignments have no solution in that case.
            previous = banks.setdefault(field, [])
            if any(frozenset((owner[1], prior)) not in separated for prior in previous):
                raise ValueError("constructor assignments may alias the same field")
            previous.append(owner[1])
        elif name not in spec["scalars" if ty == "uint" else "addresses"]:
            raise ValueError("constructor assignment has the wrong type")
        if kind in ("lit", "addr") and n >= 2**(256 if ty == "uint" else 160):
            raise ValueError("constructor literal out of range")
        seen.add(name)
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
    fixed, fields = [], []
    for name, kind, n in assignments(data):
        if isinstance(name, tuple):
            fields.append((image.banks.index(name[1]) + 1, kind, n, name[2][1]))
        else:
            fixed.append((image.slots[name], kind, n))
    return constructor.creation(image.runtime, data["constructor"]["inputs"], fixed, fields=fields,
                                distinct=distinct(data))


BINDINGS = "bindings, Batch.Schedule.atSender, Batch.FieldBinding.resolve, Batch.Source.value"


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


def certificate(data, image, init, *, closed="decide +kernel"):
    bindings, fields, updates, addresses, field_owners = [], [], [], [], {}
    arity = len(data["constructor"]["inputs"])
    args = seq(f"x{i}" for i in range(arity))
    pairs = distinct(data)
    comparisons = seq(f"({operand(a)}, {operand(b)})" for a, b in pairs)
    for name, kind, n in assignments(data):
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
            field_owners.setdefault(name[1], []).append(addr)
            fields.append(f"⟨{tag}, {owner}, {src}⟩")
            updates.append(f".assign (.field {quote(name[1])} {addr}) {value}")
            addresses.append(f"  have bank{tag}_{len(fields)} : Genesis.Endow.key {addr} {tag} = {tag << 160} + {addr} := "
                             f"Genesis.Endow.address (by omega) (by {closed})")
        else:
            bindings.append(f"⟨{image.slots[name]}, {src}⟩")
            updates.append(f".assign (.scalar {quote(name)}) {value}")
    yield f"""def creation : Bytes := {seq(init)}
def bindings : Batch.Schedule := ⟨{seq(bindings)}, {seq(fields)}, {comparisons}⟩
theorem verified : Constructed source spec ctor layout bindings creation code := by
  have safe : bindings.safe ctor.inputs := by
    intro sender args valid accepts passed"""
    if fields:
        yield from ("  " + line for step in argument_bounds(arity) for line in step.splitlines())
        yield from ("  " + eq for eq in passed_guards(pairs))
        yield from ("  " + eq for eq in addresses)
        yield f"    simp [-Nat.reduceEqDiff, {BINDINGS}, *] <;> omega"
    else:
        yield f"    exact ⟨by change (bindings.fixed.map Batch.Binding.key).Nodup; {closed}, by simp [bindings]⟩"
    yield f"""  refine ⟨parsed, by {closed}, Batch.run (by {closed}) safe,
    ?_, ?_, runtime, safe, by {closed}, by {closed}⟩"""
    yield from rejected(pairs, arity, args, closed)
    yield "  intro sender addr access args valid accepts passed"
    yield from argument_bounds(arity)
    yield from passed_guards(pairs)
    yield "  dsimp only"
    yield from addresses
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
      simp [{BINDINGS}, modulus] <;> omega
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
    yield "\n#print axioms verified"
