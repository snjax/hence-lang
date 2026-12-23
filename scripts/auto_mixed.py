"""Replay a single indexed effect and an ordinary Auto continuation as one source step."""
from dataclasses import dataclass

import auto_proof as ap
import auto_relation_proof as ir
from auto_ast import rules
from auto_relation import Access
from auto_spec import event, seq


HELPERS = """theorem separate : IR.Auto.Relation.Separate spec := by
  intro a b; simp [spec, Contract.invariant,Invariant.holdsAt,Expr.eval, FieldTotal]

theorem assignedInv (s : DSL.State) (x y v : Nat) (inv : spec.invariant s) :
    spec.invariant (IR.Auto.Relation.assigned s relationName x y v) := by
  simpa [spec,Contract.invariant,Invariant.holdsAt,FieldTotal,Expr.eval,
    IR.Auto.Relation.assigned,bind,Option.bind,pure] using inv

theorem confinedLayout : IR.Auto.Relation.confined layout = true := by decide +kernel
"""


def term(t, arg=ap.argument):
    return arg(t[1]) if t[0] == "arg" else ir.terms(t)[0]


def emitted(m, d, arg):
    declarations = {e["name"]: event(e) for e in d["events"]}
    entries = []
    for op, e, _ in rules(m["body"]):
        if op == "emit":
            entries.append(f"⟨{declarations[e.name]}, {seq(term(x, arg) for x in e.args)}⟩")
    return seq(entries)


@dataclass(frozen=True)
class Prefix:
    """The high projection remains symbolic while proving low-store arithmetic."""
    access: Access | None

    @property
    def grant(self):
        return self.access and not self.access.debit

    @property
    def debit(self):
        return self.access and self.access.debit

    @property
    def keys(self):
        return f"{term(self.access.left)} {term(self.access.right)}"

    def residuals(self):
        return ["residual0", "residual1", "residual2"] if self.debit and self.access.skip_maximum else []

    def update(self, old):
        amount = term(self.access.value)
        if self.grant:
            return amount
        if self.access.skip_maximum:
            return f"(if {old} = modulus - 1 then {old} else {old} - {amount})"
        return f"({old} - {amount})"

    def projections(self, formals, actuals, success, final):
        formals.append("(table : DSL.State)")
        actuals.append("(IR.Auto.Relation.decode layout relationName origin)")
        before = "IR.Auto.Relation.blend (state layout s) table"
        if self.debit:
            formals.append(f"(funded : {term(self.access.value)} ≤ table (.relation relationName {self.keys}))")
            actuals.append("paidFor")
        if not success:
            return before, before
        table = "table"
        if self.access:
            amount = self.update(f"table (.relation relationName {self.keys})")
            table = f"(IR.Auto.Relation.assigned table relationName {self.keys} {amount})"
        return before, f"IR.Auto.Relation.blend ({final}) {table}"

    def funding(self, indent):
        if self.access.skip_maximum:
            yield indent + "by_cases max : table charged = modulus - 1"
            yield indent + "all_goals simp [charged, modulus, relationName] at max funded"
        else:
            yield indent + "simp only [relationName] at funded"
        yield indent + "all_goals have fuel := Nat.not_lt.mpr funded"

    def equations(self, indent):
        yield indent + "all_goals by_cases q : DSL.Key.relation name a b = charged"
        yield indent + "all_goals dsimp [charged] at q"
        yield indent + "all_goals first | (subst_vars; obtain ⟨rfl,rfl,rfl⟩ := DSL.Key.relation.inj q) | have q' := Ne.symm q"
        yield indent + "all_goals try simp only [relationName] at q q'"
        yield indent + ("all_goals simp only [IR.Auto.Relation.blend.relation, IR.Auto.Relation.assigned,"
                        "relationName, Update.target, equation, Equation.holds, bne_iff_ne, *, ↓reduceIte]")

    def combine(self, j, success, proof, indent):
        if success:
            yield indent + (f"refine IR.Auto.Relation.complete dispatch.valid (dispatch.names .k{j}) env initial "
                            "confinedLayout separate ready frame low receipt inputs ?_ ?_ initial")
            rewrite = "rw [matchState]; " if self.access else ""
            yield indent + f"· {rewrite}exact {proof}"
        else:
            yield indent + (f"refine Or.inl ⟨_,_,_,IR.Auto.Relation.admitted dispatch.valid (dispatch.names .k{j}) "
                            "env initial ?_,initial,receipt,origin,Or.inl rfl,Preserves.refl⟩")
            yield indent + f"have check := {proof}.2"
            yield indent + "simp only [low,IR.Auto.Relation.unblended] at check"
            yield indent + "simpa only [IR.Auto.Relation.input,inputs] using check"


def receipt(image, j, label, call, *, indent="  "):
    result = ".staticViolation" if label == "readonly" else ".empty"
    paid = "ro,rfl,halt" if label == "readonly" else "rfl,_,halt"
    charge = ir.budget(image, "static" if label == "readonly" else "halt", indent + "  ")
    yield indent + (f"· {charge}refine Or.inl ⟨.failure {result},origin,[],IR.Auto.Relation.admitted (m := m{j}) (i := i) "
                    f"dispatch.valid (dispatch.names .k{j}) env initial ?_,initial,⟨{paid}⟩,origin,Or.inl rfl,Preserves.refl⟩")
    yield indent + f"  rw [IR.Auto.Relation.input,inputs]; exact {label}{call}"


def join(image, j, m, p, d, pc, deny, closed):
    """Establish the preconditions of one continuation on all incoming edges."""
    a = p.access
    args = [ap.argument(n) for n in range(len(m["inputs"]))]
    call = f"{j} (IR.Auto.Relation.decode layout relationName origin) e " + " ".join(
        args + [f"a{n}" for n in range(len(args))] + ["env.1"])
    yield f"""  have x : IR.Auto.Relation.Addr {term(a.left)} := {ir.terms(a.left)[1]}
  have y : IR.Auto.Relation.Addr {term(a.right)} := {ir.terms(a.right)[1]}
  have word : {term(a.value)} < modulus := {ir.terms(a.value)[1]}"""
    if a.skip_maximum:
        yield f"""  have join := IR.Auto.Relation.joined{'Costed' if image.fees else ''} (deny := {deny}) x y word initial confinedLayout
    (fun n => assignedInv _ _ _ n initial.invariant) p (by {closed}) (by {closed}) (by {closed})
  rcases join with finished | ⟨paidFor,s,residual0,residual1,residual2,matchState,ready,frame,low,logs,p⟩
  · rcases finished with ⟨active,⟨ro,halt⟩ | ⟨yes,short,{'' if image.fees else '_,'}halt⟩⟩"""
        yield from receipt(image, j, "readonly", call + " active ro", indent="    ")
        yield from receipt(image, j, "short", call + " active yes short", indent="    ")
        yield "  have start := p.fixed (Storage.one (Region.op5b (by rfl)) (by simp))"
        return
    if p.debit:
        yield f"""  have p := IR.Auto.Relation.readForUpdate.run p (by {closed}) (by simp) x y initial.registry
  have proceed := IR.Auto.Relation.charge.run (deny := {deny})
    p (by {closed}) (by simp) x y initial.registry"""
    else:
        yield f"""  have proceed := IR.Auto.Relation.Reservation.run (cap := capacity)
    (hit := {pc+55}) (deny := {deny}) p (by {closed}) (by simp) x y initial.registry"""
    yield "  rcases proceed with ⟨ro,halt⟩ | ⟨yes,proceed⟩"
    yield from receipt(image, j, "readonly", call + " ro")
    if p.debit:
        yield "  rcases proceed with ⟨short,halt⟩ | ⟨paidFor,s,done,logs,start⟩"
        yield from receipt(image, j, "short", call + " yes short")
        yield f"  have word := Nat.lt_of_le_of_lt (Nat.sub_le _ {term(a.value)}) (initial.registry.width _ _ x y)"
    else:
        yield f"""  rcases proceed with ⟨blocked,rollback⟩ | ⟨s,done,logs,start⟩
  · have plan : IR.Auto.Relation.Admitted spec layout relationName m{j} i e origin (.success 1)
        (IR.Auto.Relation.assigned (IR.Auto.Relation.decode layout relationName origin)
          relationName {p.keys} {term(a.value)}) {emitted(m,d,ap.argument)} := by
      apply IR.Auto.Relation.admitted (m := m{j}) dispatch.valid (dispatch.names .k{j}) env initial
      rw [IR.Auto.Relation.input,inputs]; exact changes{call} initial.invariant yes
    {ir.budget(image,'rollback','    ')}exact Or.inr ⟨_,_,_,_,plan,IR.Auto.Relation.full initial x y word blocked,yes,rollback⟩"""
    yield """  have low : state layout s = state layout origin := by
    apply IR.Auto.Relation.ordinary confinedLayout
    exact fun _ small => IR.Auto.Relation.below initial x y word done small
  obtain ⟨matchState,ready,frame⟩ := IR.Auto.Relation.stored initial x y word done low
    (assignedInv _ _ _ _ initial.invariant)"""


def tail(j, m, prefix, pc, gas, pred):
    """Abstract the prefix execution to avoid repeatedly reducing it in branch proofs."""
    residual = prefix.residuals()
    params = [ap.argument(n) for n in range(len(m["inputs"]))]
    binders = params + residual
    fields = {"env": "e.Valid", "initial": "IR.Auto.Relation.Sound spec layout relationName capacity origin"}
    fields.update({f"arg{n}": f"{ap.load(n)} = {v}" for n, v in enumerate(params)})
    fields["inputs"] = f"StaticABI.args m{j} i = {seq(params)}"
    fields.update({f"a{n}": f"{v} < 2^{ap.WIDTH[m['inputs'][n]]}" for n, v in enumerate(params)})
    before = "(IR.Auto.Relation.decode layout relationName origin)"
    old = f"(IR.Auto.Relation.table relationName {before} {prefix.keys})"
    if prefix.debit:
        fields["paidFor"] = f"{term(prefix.access.value)} ≤ {old}"
    else:
        fields["yes"] = "e.static = false"
    fields["matchState"] = (f"IR.Auto.Relation.decode layout relationName s = "
                            f"IR.Auto.Relation.assigned {before} relationName {prefix.keys} {prefix.update(old)}")
    fields["ready"] = "IR.Auto.Relation.Sound spec layout relationName capacity s"
    fields["frame"] = ("IR.Auto.Relation.Writes capacity relationName origin s "
                       "(IR.Auto.Relation.decode layout relationName s)")
    fields["low"] = "state layout s = state layout origin"
    fields["logs"] = "s.logs = origin.logs"
    yield f"theorem tail{j} {{i : Input}} {{e : Storage.Env}} {{origin s : Storage.State}}"
    if binders:
        yield "    {" + " ".join(binders) + " : Nat}"
    for name, prop in fields.items():
        yield f"    ({name} : {prop})"
    yield f"""    (start : Reached code i e origin {gas} ⟨{pc},{seq(residual)},[]⟩ s) :
    {pred} m{j} i e origin := by
  intro _
  have good := ready.ordinary"""
    return f"  exact tail{j} {' '.join(fields)} (start.relax (by decide +kernel)) initial"


def arm(j, m, access, d, image, tactics):
    prefix = Prefix(access)
    closed, start = tactics.closed, image.starts[j]
    if access:
        entries = emitted(m, d, lambda n: f"p{n}") if prefix.grant else "[]"
        yield from ir.obligations(j, m, access, mixed=True, entries=entries)
    yield from ap.screen(j, m, image, closed)
    pc = start + 9*len(ap.checks(m))
    first = pc
    steps, stack = [], []
    if access:
        for t in (access.value, access.left, access.right):
            pc, block = ir.operand(image, pc, stack, t)
            steps.extend(block)
        dst = pc + (40 if access.skip_maximum else 30 if access.debit else 69)
    else:
        dst = pc
    proofs = []
    parts = list(ap.continuation(j, m, image, proofs, d, [], tactics, dst, prefix.residuals(), prefix=prefix))
    body = [part.emit(proofs) if isinstance(part, ap.Arithmetic) else part for part in parts]
    yield from proofs
    if access:
        apply = yield from tail(j, m, prefix, dst, 30000 if access.debit else 72000, ir.predicate(image))
        yield from body
    yield f"""theorem arm{j} : Handles spec code layout {ir.predicate(image)} m{j} {start} (fun _ => []) := by
  intro i e origin env _ accepted p initial
  change Reached code i e origin 235 ⟨{start},[],[]⟩ origin at p"""
    tests = ap.checks(m)
    if tests:
        yield f"  obtain ⟨ranges,p⟩ := screen{j}.clean accepted p (by simp)"
        yield f"  change Reached code i e origin {235+25*len(tests)} ⟨{first},[],[]⟩ origin at p"
    for k, (n, bits) in enumerate(tests):
        yield f"  have a{n} : {ap.load(n)} < 2^{bits} := ranges{'.2'*k}.1"
    for n, ty in enumerate(m["inputs"]):
        if ty == "uint":
            yield f"  have a{n} := uintArg i {4+32*n}"
    yield from steps
    yield f"  have inputs : StaticABI.args m{j} i = {seq(ap.load(n) for n in range(len(m['inputs'])))} := rfl"
    for n in range(len(m["inputs"])):
        reads = " p" if ap.load(n) in stack else ""
        yield f"  generalize arg{n} : {ap.load(n)} = param{n} at a{n} inputs{reads}"
    if access:
        yield from join(image, j, m, prefix, d, pc, image.reject + 4, closed)
        yield apply
    else:
        yield """  let s := origin
  have start := p
  have ready := initial
  have good := ready.ordinary
  have frame : IR.Auto.Relation.Writes capacity relationName origin s
    (IR.Auto.Relation.decode layout relationName s) := Or.inl rfl
  have low : state layout s = state layout origin := rfl"""
        yield from body
