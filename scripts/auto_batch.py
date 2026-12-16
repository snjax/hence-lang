"""Emit a constructor for a fixed ABI and arbitrary runtime argument values."""
from auto_ast import rules
from auto_spec import quote, seq


def assignments(data):
    """The same argument may initialize many fields, each field is written once."""
    ctor = data["constructor"]
    spec = data["ast"]["contract"]
    types = ctor["inputs"]
    if not types or any(t not in ("uint", "address") for t in types):
        raise ValueError("constructor parameters must be Nat or address")

    def address(x):
        return x == ("sender", None) or (x[0] == "arg" and types[x[1]] == "address")

    seen, banks = set(), set()
    for op, name, x in rules(ctor["body"]):
        if op == "check" and address(x):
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
            if field in banks:
                raise ValueError("constructor assignments may alias the same field")
            banks.add(field)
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
    return constructor.creation(image.runtime, data["constructor"]["inputs"], fixed, fields=fields)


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


def certificate(data, image, init, *, closed="decide +kernel"):
    bindings, fields, updates, addresses, field_owners = [], [], [], [], {}
    arity = len(data["constructor"]["inputs"])
    args = seq(f"x{i}" for i in range(arity))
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
            owner, addr = (".caller", "sender") if index is None else (f".arg {index}", f"x{index}")
            field_owners[name[1]] = addr
            fields.append(f"⟨{tag}, {owner}, {src}⟩")
            updates.append(f".assign (.field {quote(name[1])} {addr}) {value}")
            addresses.append(f"  have bank{tag} : Genesis.Endow.key {addr} {tag} = {tag << 160} + {addr} := "
                             f"Genesis.Endow.address (by omega) (by {closed})")
        else:
            bindings.append(f"⟨{image.slots[name]}, {src}⟩")
            updates.append(f".assign (.scalar {quote(name)}) {value}")
    yield f"""def creation : Bytes := {seq(init)}
def bindings : Batch.Schedule := ⟨{seq(bindings)}, {seq(fields)}⟩
theorem verified : Constructed source spec ctor layout bindings creation code := by
  have safe : bindings.safe ctor.inputs := by
    intro sender args valid accepts"""
    if fields:
        yield from ("  " + line for step in argument_bounds(arity) for line in step.splitlines())
        yield from ("  " + eq for eq in addresses)
        yield f"    simp [-Nat.reduceEqDiff, {BINDINGS}, *] <;> omega"
    else:
        yield f"    exact ⟨by change (bindings.fixed.map Batch.Binding.key).Nodup; {closed}, by simp [bindings]⟩"
    yield f"""  refine ⟨parsed, by {closed}, Batch.run (by {closed}) safe,
    ?_, runtime, safe, by {closed}, by {closed}⟩
  intro sender addr access args valid accepts"""
    yield from argument_bounds(arity)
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
      List.foldlM, bind, Option.bind, pure{close}] <;> rfl"""
    yield from equations(image, batch=True, field_owners=field_owners)
    yield "\n#print axioms verified"
