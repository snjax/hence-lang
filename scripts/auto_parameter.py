"""Single ABI-word scalar initialization, independent of the deployment argument."""
import auto_batch
from auto_ast import rules
from auto_spec import quote, seq


def assignment(data):
    ctor = data["constructor"]
    inputs = ctor["inputs"]
    writes = list(rules(ctor["body"]))
    if inputs not in (["uint"], ["address"]) or len(writes) != 1:
        raise ValueError("expected a constructor assigning its single Nat or address parameter")
    op, name, arg = writes[0]
    fields = "addresses" if inputs == ["address"] else "scalars"
    if op != "assign" or arg != ("arg", 0) or name not in data["ast"]["contract"][fields]:
        raise ValueError("expected the constructor to store its argument unchanged")
    return name, 160 if fields == "addresses" else 256


def batch(data):
    if "constructor" not in data:
        return False
    try:
        assignment(data)
    except ValueError:
        return True
    return False


def reserve(data, pinned):
    pinned = dict(pinned or {})
    for name, _, _ in auto_batch.assignments(data):
        if name not in pinned:
            key = next((k for k in range(256) if k not in pinned.values()), None)
            if key is None:
                raise ValueError("no free constructor slot")
            pinned[name] = key
    return pinned


def creation(data, image):
    if batch(data):
        return auto_batch.creation(data, image)
    name, bits = assignment(data)
    key = image.slots[name]
    runtime = image.runtime
    bad = 27 if bits == 256 else 34
    offset = bad + 4
    # Reject payment or a suffix other than one ABI word. Copy the runtime
    # and argument together. The argument is read just beyond the result.
    init = bytes([0x61]) + (offset + len(runtime) + 32).to_bytes(2, "big")
    init += bytes([0x38, 0x18, 0x34, 0x17, 0x60, bad, 0x57])
    init += bytes([0x61]) + (len(runtime) + 32).to_bytes(2, "big")
    init += bytes([0x60, offset, 0x5f, 0x39, 0x61]) + len(runtime).to_bytes(2, "big")
    init += bytes([0x80, 0x51])
    if bits != 256:
        init += bytes([0x80, 0x60, bits, 0x1c, 0x60, bad, 0x57])
    init += bytes([0x60, key, 0x55, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd])
    assert len(init) == offset
    return init + runtime


def certificate(data, image, init, *, closed="decide +kernel"):
    if batch(data):
        yield from auto_batch.certificate(data, image, init, closed=closed)
        return
    name, bits = assignment(data)
    key = image.slots[name]
    yield f"""def creation : Bytes := {seq(init)}
theorem verified : Parameterized source spec ctor layout {key} {bits} creation code := by
  refine ⟨parsed, by {closed}, by {closed}, Parameter.run (by {closed}),
    ?_, runtime, by {closed}⟩
  intro sender addr access x valid bound
  dsimp only
  have good : Good spec layout ((Deployment.initial addr access).store {{}} {key} x) := by
    constructor
    · simp [Storage.State.Valid, Storage.State.store, Deployment.initial, Storage.State.touch, modulus]
      all_goals intro k _ <;> repeat' first | split | decide | omega
    · simp [spec, Contract.invariant, Ty.fits, Invariant.holdsAt, Expr.eval, state, layout,
        slot, List.lookup, Storage.State.store, Storage.State.touch, Deployment.initial,
        bind, Option.bind, pure, bound] <;> omega
  have accepts : ctor.toSignature.accepts [x] = true := by
    simp [ctor, Signature.accepts, Ty.fits, bound]
  refine ⟨⟨dispatch.valid, by {closed}, decide_eq_true valid, accepts,
    {{result := .success 0, updates := [.assign (.scalar {quote(name)}) x]}},
    ?_,rfl,?_,good.2⟩,good⟩
  · change ctor.execute {{args := [x], sender := sender}} [] = some _
    simp only [Method.execute, accepts]
    rfl
  · apply namedEquations (l := layout) rfl
    · simp [layout, Update.target]
    · intros; rfl
    · simp [layout, state, List.lookup, equation, Equation.holds, Update.target, empty,
        Storage.State.store, slot, Deployment.initial, Storage.State.touch]

#print axioms verified"""
