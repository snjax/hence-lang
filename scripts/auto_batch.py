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


def push(n, width=None):
    if width is None:
        width = (n.bit_length()+7)//8
    return bytes([0x5f+width]) + n.to_bytes(width, "big")


def creation(data, image):
    # Copy code and ABI arguments together. Validate the complete suffix
    # before the first SSTORE, even when some parameters go unused.
    size = len(image.runtime)
    types = data["constructor"]["inputs"]
    copied = size + 32*len(types)

    def load(index):
        return push(size+32*index, 2) + b"\x51"

    guards = b"".join(load(i) + bytes.fromhex("60a01c600b57")
                      for i, ty in enumerate(types) if ty == "address")
    stores = bytearray()
    for name, kind, n in assignments(data):
        stores += load(n) if kind == "arg" else b"\x33" if kind == "sender" else push(n)
        stores += push(image.slots[name]) + b"\x55"
    offset = 24 + len(guards) + len(stores) + 5
    if offset + copied > 49152:
        raise ValueError("creation code and ABI arguments exceed EIP-3860 size limit")
    head = push(offset + copied, 2) + bytes.fromhex("3818341715600f575b5f5ffd")
    loader = b"\x5b" + push(copied, 2) + push(offset, 2) + b"\x5f\x39"
    init = head + loader + guards + stores + push(size, 2) + b"\x5f\xf3"
    assert len(init) == offset
    return init + image.runtime


def certificate(data, image, init):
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
  refine ⟨parsed, by decide +kernel, Batch.run (by decide +kernel) (by decide +kernel),
    ?_, runtime, by decide +kernel⟩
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
  refine ⟨⟨dispatch.valid, by decide +kernel, decide_eq_true valid, accepts,
    {{result := .success 0, updates := {seq(updates)}}},
    ?_,rfl,?_,good.2⟩,good⟩
  · change ctor.execute {{args := {args}, sender := sender}} [] = some _
    simp only [Method.execute, accepts]
    simp [ctor, DSL.Frame.step, DSL.Frame.apply, enabled, Change.update, Expr.key, Expr.eval,
      List.foldlM, bind, Option.bind, pure] <;> rfl
  · apply namedEquations
    · simp [layout, Update.target]
    · intros; rfl
    · simp [layout, state, List.lookup, equation, Equation.holds, Update.target, empty,
        Batch.apply, bindings, Batch.Source.value, Storage.State.store, slot,
        Deployment.initial, Storage.State.touch]

#print axioms verified"""
