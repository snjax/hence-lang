"""Bind every indexed body to its decoded inputs, source equations and physical writes."""
from copy import copy

import auto_extension
import auto_instruction
import auto_unique
import auto_proof as ap
from auto_relation import describe, project
from auto_spec import quote, seq
from auto_trust import Tactics
from indexed_relation import MAX_CAPACITY


def terms(key):
    op, n = key
    if op == "arg":
        return ap.load(n), f"a{n}"
    if op == "sender":
        return "e.caller", "env.1"
    if op in ("addr", "lit"):
        return str(n), "(by decide +kernel)"
    raise ValueError("unexpected relation key")


def operand(image, pc, stack, key):
    op, n = key
    value = terms(key)[0]
    if op == "sender":
        stack.insert(0, value)
        return pc + 1, ["  have p := caller p rfl (by simp)"]
    if op == "arg":
        offset = 4 + n*32
        stack.insert(0, offset)
        step = auto_instruction.step(image, pc, "p", 3, pc + 2, stack)
        stack[0] = value
        load = auto_instruction.step(image, pc + 2, "p", 3, pc + 3, stack)
        return pc + 3, [f"  have p := {step}", f"  have p := {load}"]
    end = pc + 1 + (n.bit_length() + 7) // 8
    stack.insert(0, value)
    step = auto_instruction.step(image, pc, "p", 3 if n else 2, end, stack)
    return end, [f"  have p := {step}"]


def obligations(j, m, a, *, mixed=False, entries="[]", compact_debits=False):
    """Keep arbitrary mathematical parameters opaque while simplifying the source."""
    args = [f"p{n}" for n in range(len(m["inputs"]))]
    bounds = " ".join(f"(a{n} : p{n} < 2^{ap.WIDTH[ty]})" for n, ty in enumerate(m["inputs"]))
    bind = f"{j} (s : DSL.State) (e : Storage.Env)"
    if args:
        bind += f" ({' '.join(args)} : Nat) {bounds}"

    if mixed:
        bind += " (caller : e.caller < 2^160)"

    def symbol(key):
        return args[key[1]] if key[0] == "arg" else terms(key)[0]

    key = f"relationName {symbol(a.left)} {symbol(a.right)}"
    goal = f"Meets m{j} {{args := {seq(args)}, sender := e.caller, read := s, static := e.static}} spec s"
    simplify = "wireArgs" if mixed else "invariantClear"
    sim = f"""simp [Meets, m{j}, Method.execute, Signature.accepts, List.zip, Ty.fits, List.foldlM,
    DSL.Frame.step, DSL.Frame.apply, DSL.Frame.fail, DSL.Frame.close, Failure.fromNotice, enabled, Change.update,
    Expr.eval, Expr.key, Expr.output, Method.outputValue, underfunded, Equation.underfunded,
    equation, Update.target, Plan.realizes, Visible, bind, Option.bind, pure,
    IR.Auto.Relation.table, relationName, {simplify}, *]"""
    if a.value is None:
        val = f"IR.Auto.Relation.table relationName s {symbol(a.left)} {symbol(a.right)}"
        inv = " (inv : spec.invariant s)" if mixed else ""
        yield f"""theorem view{bind}{inv} (width : {val} < 2^256) :
    {goal} s (.success ({val})) := by
  simp only [IR.Auto.Relation.table,relationName] at width
  {sim}
  all_goals simp [Equations,equation,Equation.holds]"""
    elif a.debit:
        val = f"IR.Auto.Relation.table relationName s {symbol(a.left)} {symbol(a.right)}"
        amount = symbol(a.value)
        maximum = f"{val} = modulus - 1"
        active = f" (active : ¬{maximum})" if a.skip_maximum else ""
        # Keep operands abstract when eliminating enabled, underfunded and the debit equations.
        prep = "simp only [IR.Auto.Relation.table, relationName, modulus] at "
        if a.skip_maximum and not mixed:
            yield f"""theorem skipped{bind} (full : {maximum}) :
    {goal} s (.success 1) := by
  {prep}full
  {sim}
  all_goals simp [Equations,equation,Equation.holds]"""
        simple = f"\n  {prep}active" if a.skip_maximum else ""
        yield f"""theorem readonly{bind}{active} (ro : e.static = true) :
    {goal} s (.failure .staticViolation) := by{simple}
  {sim}

theorem short{bind}{active} (w : e.static = false) (short : {val} < {amount}) :
    {goal} s (.failure .empty) := by{simple}
  {prep}short
  {sim}"""
        if mixed:
            yield "  all_goals try simp [spec]"
            return
        if not compact_debits:
            yield ""
        yield f"""theorem changes{bind}{active} (w : e.static = false) (enough : {amount} ≤ {val}) :
    {goal} (IR.Auto.Relation.assigned s {key} ({val} - {amount})) (.success 1) := by{simple}
  have funded := Nat.not_lt.mpr enough
  {prep}funded
  {sim}
  apply IR.Auto.Relation.assigned.debit
  exact enough"""
    elif mixed:
        yield f"""theorem readonly{bind} (ro : e.static = true) :
    {goal} s (.failure .staticViolation) := by
  {sim}

theorem changes{bind} (inv : spec.invariant s) (w : e.static = false) :
    {goal} (IR.Auto.Relation.assigned s {key} {symbol(a.value)}) (.success 1) {entries} := by
  {sim}
  all_goals simp only [spec,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,forall_const,or_false,true_and,and_true]
  all_goals first
  | exact ⟨by apply IR.Auto.Relation.assigned.equations, assignedInv _ _ _ _ inv⟩
  | simp [spec,Contract.invariant,Invariant.holdsAt,Expr.eval,FieldTotal,IR.Auto.Relation.assigned,bind,Option.bind,pure] at inv ⊢
    exact ⟨by apply IR.Auto.Relation.assigned.equations, inv⟩"""
    else:
        yield f"""theorem readonly{bind} (ro : e.static = true) :
    {goal} s (.failure .staticViolation) := by
  {sim}

theorem changes{bind} (w : e.static = false) :
    {goal} (IR.Auto.Relation.assigned s {key} {symbol(a.value)}) (.success 1) := by
  {sim}
  apply IR.Auto.Relation.assigned.equations"""


def predicate(image):
    return "pricedPost" if image.fees else "post"


def budget(image, proof, indent="  "):
    """Pair the original source receipt with the exact execution cost witness."""
    if not image.fees:
        return ""
    price = ".inl ⟨ro,halt⟩" if proof == "static" else f".done {proof} (by decide +kernel)"
    return f"refine ⟨fun _ => ?_, {price}⟩\n{indent}"


def arm(j, m, a, image, closed, *, mixed=False, compact_debits=False):
    pc = image.starts[j]
    yield from obligations(j, m, a, mixed=mixed, compact_debits=compact_debits)
    yield from ap.screen(j, m, image, closed)
    yield f"""theorem arm{j} : Handles spec code layout {predicate(image)} m{j} {pc} (fun _ => []) := by
  intro i e s env good accepted p ready
  change Reached code i e s 235 ⟨{pc},[],[]⟩ s at p"""
    tests = ap.checks(m)
    if tests:
        yield f"  obtain ⟨ranges,p⟩ := screen{j}.clean accepted p (by simp)"
        pc += 9*len(tests)
        yield f"  change Reached code i e s {235+25*len(tests)} ⟨{pc},[],[]⟩ s at p"
    for k, (n, bits) in enumerate(tests):
        yield f"  have a{n} : {ap.load(n)} < 2^{bits} := ranges{'.2'*k}.1"
    for n, ty in enumerate(m["inputs"]):
        if ty == "uint":
            yield f"  have a{n} := uintArg i {4+32*n}"
    stack = []
    for key in (a.value, a.left, a.right):
        if key is not None:
            pc, steps = operand(image, pc, stack, key)
            yield from steps
    x, u = terms(a.left)
    y, v = terms(a.right)
    yield f"""  have x : IR.Auto.Relation.Addr {x} := {u}
  have y : IR.Auto.Relation.Addr {y} := {v}"""
    admit = f"IR.Auto.Relation.admitted (m := m{j}) (i := i) dispatch.valid (dispatch.names .k{j}) env ready"
    args = [ap.load(n) for n in range(len(m['inputs']))]
    call = f"{j} (IR.Auto.Relation.decode layout relationName s) e " + " ".join(
        args + [f"a{n}" for n in range(len(args))])
    if a.value is None:
        frame = "s,Or.inl rfl,Preserves.refl" if mixed else "Or.inl rfl"
        if mixed:
            call += " env.1 ready.invariant"
        val = f"(IR.Auto.Relation.table relationName (IR.Auto.Relation.decode layout relationName s) {x} {y})"
        yield f"""  have p := IR.Auto.Relation.lookup.run p (by {closed}) (by simp) x y ready.registry
  have paid := answerSized p (by {closed}) (by simp)
  have width : {val} < 2^256 := ready.registry.width _ _ x y
  let t := (s.touch (IR.Auto.Relation.index {y})).touch
    (IR.Auto.Relation.slot (s.current (IR.Auto.Relation.index {y})) {x})
  have unchanged : t.current = s.current := rfl
  obtain ⟨same,next⟩ := ready.same unchanged (storageMap.stable.same unchanged)
  {budget(image,'paid')}refine Or.inl ⟨.success {val},t,[],{admit} ?_,next,⟨rfl,fun _ => rfl,_,paid⟩,{frame}⟩
  simp only [same]
  exact view{call} width"""
        return
    n, width = terms(a.value)
    if a.debit:
        val = f"(IR.Auto.Relation.table relationName (IR.Auto.Relation.decode layout relationName s) {x} {y})"
        yield f"""  have p := IR.Auto.Relation.readForUpdate.run p (by {closed}) (by simp) x y ready.registry
  have width : {val} < modulus := ready.registry.width _ _ x y"""
        pc += 20
        if a.skip_maximum:
            pc += 7
            yield f"""  rcases IR.Auto.Relation.skipMaximum.run (next := {pc+10}) p (by {closed}) (by simp) width with
    ⟨maximum,p⟩ | ⟨active,p⟩
  · have p := p.fixed (Storage.one (Region.op5b (by rfl)) (by simp))
    have p := p.fixed (Storage.one (Storage.step_next (Proof.Steps.push1 (a := 1) (by rfl) (by rfl))) (by simp))
    have paid := answerSized p (by {closed}) (by simp)
    let t := (s.touch (IR.Auto.Relation.index {y})).touch
      (IR.Auto.Relation.slot (s.current (IR.Auto.Relation.index {y})) {x})
    have unchanged : t.current = s.current := rfl
    obtain ⟨same,next⟩ := ready.same unchanged (storageMap.stable.same unchanged)
    {budget(image,'paid','    ')}refine Or.inl ⟨.success 1,t,[],{admit} ?_,next,⟨rfl,fun _ => rfl,_,paid⟩,Or.inl rfl⟩
    simp only [same]
    exact skipped{call} maximum"""
            call += " active"
        yield f"""  have proceed := IR.Auto.Relation.charge.run (deny := {image.reject + 4}) p (by {closed}) (by simp) x y ready.registry
  rcases proceed with ⟨ro,halt⟩ | ⟨writable,proceed⟩
  · {budget(image,'static','    ')}refine Or.inl ⟨.failure .staticViolation,s,[],{admit} ?_,ready,⟨ro,rfl,halt⟩,Or.inl rfl⟩
    exact readonly{call} ro
  rcases proceed with ⟨short,halt⟩ | ⟨funded,t,done,logs,p⟩
  · {budget(image,'halt','    ')}refine Or.inl ⟨.failure .empty,s,[],{admit} ?_,ready,⟨rfl,_,halt⟩,Or.inl rfl⟩
    exact short{call} writable short
  have word : {val} - {n} < modulus := Nat.lt_of_le_of_lt (Nat.sub_le _ _) width
  have plan : IR.Auto.Relation.Admitted spec layout relationName m{j} i e s (.success 1)
      (IR.Auto.Relation.assigned (IR.Auto.Relation.decode layout relationName s) relationName {x} {y} ({val} - {n})) [] := by
    apply {admit}
    exact changes{call} writable funded"""
        pc += 10
        if a.skip_maximum:
            yield "  have p := p.fixed (Storage.one (Region.op5b (by rfl)) (by simp))"
            pc += 1
    else:
        yield f"""  have word : {n} < modulus := {width}
  have proceed := IR.Auto.Relation.Reservation.run (cap := capacity) (hit := {pc+55}) (deny := {image.reject + 4})
    p (by {closed}) (by simp) x y ready.registry
  rcases proceed with ⟨ro,halt⟩ | ⟨writable,proceed⟩
  · {budget(image,'static','    ')}refine Or.inl ⟨.failure .staticViolation,s,[],{admit} ?_,ready,⟨ro,rfl,halt⟩,Or.inl rfl⟩
    exact readonly{call} ro
  have plan : IR.Auto.Relation.Admitted spec layout relationName m{j} i e s (.success 1)
      (IR.Auto.Relation.assigned (IR.Auto.Relation.decode layout relationName s) relationName {x} {y} {n}) [] := by
    apply {admit}
    exact changes{call} writable
  rcases proceed with ⟨blocked,rollback⟩ | ⟨t,done,logs,p⟩
  · {budget(image,'rollback','    ')}exact Or.inr ⟨_,_,_,_,plan,IR.Auto.Relation.full ready x y word blocked,writable,rollback⟩"""
        pc += 69
    yield f"""  have low : state layout t = state layout s := by
    apply IR.Auto.Relation.low (by {closed})
    exact fun _ small => IR.Auto.Relation.below ready x y word done small
  obtain ⟨matchState,next,frame⟩ := IR.Auto.Relation.stored ready x y word done low (invariantClear _)
  simp only [←matchState] at plan
  have p := {auto_instruction.step(image,pc,"p",3,pc+2,[1])}
  have paid := answerSized p (by {closed}) (by simp)
  {budget(image,'paid')}exact Or.inl ⟨_,_,_,plan,next,⟨logs,by simp [writable],_,paid⟩,frame⟩"""


def generate(raw, data, image, init, *, trust=None, compact_debits=False, fees=None, creation_limit=None):
    mixed = "constructor" in data
    accesses, tails = project(data) if mixed else (describe(data), None)
    d = data["ast"]["contract"]
    tactics = Tactics(trust)
    closed = tactics.closed
    image = copy(image)
    if fees is not None:
        if not fees or len(fees) != len(d["methods"]) or creation_limit is None:
            raise ValueError("indexed Auto needs creation gas and one fee per method")
        image.fees = tuple(fees)
        yield "import Hence.IR.Auto.FrameGas"
        yield "import Hence.IR.Auto.Relation.Funding"
        yield "import Hence.IR.Auto." + ("ConstructorGas" if mixed else "CreationGas")
    image.replay = auto_instruction.Replay(d)
    if mixed:
        import auto_mixed
        image.totals = tuple(i["sum"] for i in d["invariants"])
        image.individual = ()
        yield "import Hence.IR.Auto.Relation.Join"
        if image.totals:
            yield "import Hence.DSL.Conservation"
    yield """import Hence.IR.Auto.Relation.Runtime
import Hence.IR.Auto.Relation.Blocks
import Hence.DSL.Property.Unique"""
    yield from ap.header(raw, data, image, closed, indexed=True)
    yield from auto_unique.certificate(d, data.get("constructor"), tactics)
    yield from ap.storage_map(image)
    yield from auto_extension.certificate(data, image, closed)
    post = "Mixed" if mixed else "Post"
    yield f"""def relationName := {quote(d["relations"][0])}
def capacity : Nat := {MAX_CAPACITY}
def post := IR.Auto.Relation.{post} spec layout relationName capacity code
"""
    if image.fees:
        entries = seq(f"({quote(m['name'])}, {k})" for m, k in zip(d["methods"], image.fees, strict=True))
        yield f"def fees : Fees := {entries}"
        yield "def pricedPost := IR.Auto.Relation.Costed spec layout relationName capacity code fees post"
    if mixed:
        yield auto_mixed.HELPERS
        if image.totals:
            yield ap.auto_totals.PAIR
    for j, (m, row) in enumerate(zip(d["methods"], accesses, strict=True)):
        if mixed and (row is None or row.value is not None):
            yield from auto_mixed.arm(j, tails[j], row, d, image, tactics)
        else:
            yield from arm(j, m, row, image, closed, mixed=mixed, compact_debits=compact_debits)
    name = "metered" if image.fees else "runtime"
    yield f"""theorem {name} : Routed spec layout code {predicate(image)} := by
  apply dispatch.routePost
  · intro k
    cases k"""
    for j in range(len(accesses)):
        yield f"    · exact arm{j}"
    yield "  · intro k\n    cases k"
    for j, m in enumerate(d["methods"]):
        if ap.checks(m):
            yield f"    · exact screen{j}.dirty (keep := false)"
        else:
            yield f"    · exact uintClean (pc := {image.starts[j]}) (keep := false) m{j} (by {closed})"
    if image.fees:
        yield "theorem runtime : Routed spec layout code post := IR.Auto.Relation.unpriced metered"
    if mixed:
        import auto_batch
        yield from auto_batch.certificate(data, image, init, closed=closed, indexed=True)
        if image.fees:
            yield (f"theorem creationBound : ConstructorGas creation code ctor.inputs.length {creation_limit} "
                   ":= constructed.creationGas (by decide +kernel)")
        yield "end Hence.Generated"
        return
    yield f"""def creation : Bytes := {seq(init)}
def assignments : Genesis := ⟨[],[],[]⟩

theorem verified : IR.Auto.Relation.Verified source spec layout relationName capacity assignments creation code := by
  refine ⟨parsed,rfl,by {closed},by {closed},Genesis.run (by {closed}) (by {closed}),?_,runtime,by {closed},by {closed}⟩
  intro sender addr access valid
  dsimp only
  have zero : IR.Auto.Relation.decode layout relationName (Deployment.initial addr access) = empty := by
    exact IR.Auto.Relation.zero (by {closed}) _ _ _
  refine ⟨⟨dispatch.valid,decide_eq_true valid,{{result := .success 0}},rfl,rfl,?_,invariantClear _⟩,
      ⟨⟨fun _ _ => by change 0 < modulus; decide,invariantClear _⟩,invariantClear _,?_⟩⟩
  · change Equations [] empty (IR.Auto.Relation.decode layout relationName (Deployment.initial addr access))
    rw [zero]; simp [Equations,equation,Equation.holds]
  · change IR.Auto.Relation.Valid capacity (fun _ => 0)
      (IR.Auto.Relation.table relationName (IR.Auto.Relation.decode layout relationName (Deployment.initial addr access)))
    rw [zero]
    exact IR.Auto.Relation.initial (by decide)
#print axioms verified"""
    if image.fees:
        yield (f"theorem creationBound : CreationGas creation code {creation_limit} "
               ":= Genesis.creationGas verified.creation (by decide +kernel)")
    yield "end Hence.Generated"
