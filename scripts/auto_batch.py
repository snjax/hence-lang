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
    seen = set()
    for op, name, x in rules(ctor["body"]):
        if op != "assign" or x[0] not in ("arg", "sender", "lit", "addr") or name in seen:
            raise ValueError("expected one constructor assignment per initialized field")
        kind, n = x
        ty = types[n] if kind == "arg" else "uint" if kind == "lit" else "address"
        if name not in spec["scalars" if ty == "uint" else "addresses"]:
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
    fields = [(image.slots[name], kind, n) for name, kind, n in assignments(data)]
    return constructor.creation(image.runtime, data["constructor"]["inputs"], fields)


def equations(image, *, batch):
    """Scalar constructor writes must leave every owner's field at zero."""
    if image.banks:
        # auto_proof dispatches to this module via auto_parameter. Reuse the
        # runtime key split without relying on the fixed Genesis assignments.
        from auto_proof import field_equations
        simplify = ", empty, slot, Deployment.initial"
        if batch:
            simplify += ", Batch.apply, bindings, Batch.Source.value"
        yield "  · unfold DSL.Equations"
        yield from field_equations(image, "    ", simplify)
        return
    yield """  · apply namedEquations (l := layout) rfl
    · simp [layout, Update.target]
    · intros; rfl
    · simp [layout, state, List.lookup, equation, Equation.holds, Update.target, empty,"""
    if batch:
        yield """        Batch.apply, bindings, Batch.Source.value, Storage.State.store, slot,
        Deployment.initial, Storage.State.touch]"""
    else:
        yield "        Storage.State.store, slot, Deployment.initial, Storage.State.touch]"


def certificate(data, image, init, *, closed="decide +kernel"):
    bindings, updates = [], []
    arity = len(data["constructor"]["inputs"])
    args = seq(f"x{i}" for i in range(arity))
    for name, kind, n in assignments(data):
        if kind == "arg":
            src, value = f".arg {n}", f"x{n}"
        elif kind == "sender":
            src, value = ".caller", "sender"
        else:
            src, value = f".lit {n}", str(n)
        bindings.append(f"⟨{image.slots[name]}, {src}⟩")
        updates.append(f".assign (.scalar {quote(name)}) {value}")
    yield f"""def creation : Bytes := {seq(init)}
def bindings : List Batch.Binding := {seq(bindings)}
theorem verified : Constructed source spec ctor layout bindings creation code := by
  refine ⟨parsed, by {closed}, Batch.run (by {closed}) (by {closed}),
    ?_, runtime, by {closed}⟩
  intro sender addr access args valid accepts
  have arity : args.length = {arity} := (eq_of_beq (Bool.and_eq_true_iff.mp accepts).1).symm"""
    for i in range(arity):
        yield f"""  rcases args with _ | ⟨x{i},args⟩
  · simp at arity"""
    # Reduce each frame before the next write reads it. A single rfl on
    # Method.execute repeatedly unfolds the entire prefix of pending updates.
    yield f"""  have rest : args = [] := by simpa using arity
  subst args
  dsimp only
  have bounds := accepts
  simp [ctor, Signature.accepts, Ty.fits] at bounds
  have good : Good spec layout (Batch.apply sender {args} bindings (Deployment.initial addr access)) := by
    constructor
    · apply Batch.valid (by simp [Storage.State.Valid, Deployment.initial, modulus])
      simp [bindings, Batch.Source.value, modulus] <;> omega
    · simp [spec, Contract.invariant, Ty.fits, Invariant.holdsAt, Expr.eval, state, layout,
        slot, List.lookup, Batch.apply, bindings, Batch.Source.value, Storage.State.store,
        Storage.State.touch, Deployment.initial, bind, Option.bind, pure] <;> omega
  refine ⟨⟨dispatch.valid, by {closed}, decide_eq_true valid, accepts,
    {{result := .success 0, updates := {seq(updates)}}},
    ?_,rfl,?_,good.2⟩,good⟩
  · change ctor.execute {{args := {args}, sender := sender}} [] = some _
    simp only [Method.execute, accepts]
    simp [ctor, DSL.Frame.step, DSL.Frame.apply, enabled, Change.update, Expr.key, Expr.eval,
      List.foldlM, bind, Option.bind, pure] <;> rfl"""
    yield from equations(image, batch=True)
    yield "\n#print axioms verified"
