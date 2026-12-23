"""Propose Lean terms. No input may contribute tactic text or a binder name."""
from auto_bounds import Hints, wide_coefficient
from auto_ast import Split, expr, formula, initial, initial_plan, paths, preconditions, rules, unconditional
import auto_fullmath as fm
import auto_totals
import auto_unique
import auto_instruction
from auto_instruction import step
import auto_parameter
import auto_pack
import auto_extension
import auto_probe
from copy import deepcopy
from dataclasses import replace
import re
from auto_spec import quote, seq, model, error, event, term
from auto_trust import Tactics


LEAF_IMPORT = "import Hence.IR.Auto.Leaf"
POSITIVE_DEBIT = "-- Recheck debit equations after positive guards"


def storage_map(image):
    """Propose physical owners. Lean checks each decoder on arbitrary words."""
    yield """
theorem storageMap : StorageMap spec layout := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · simp [Durable, layout] <;> repeat' first | constructor | (intro a b same; rw [same])
  · intro k mem
    simp [occupied, layout] at mem"""
    if not image.slots:
        return
    yield "    rcases mem with " + " | ".join("rfl" for _ in range(len(image.slots) + len(image.wide)))
    packed = {p.low: p for p in image.packing}
    for key in image.slots:
        if key in image.wide:
            lo, hi = image.slots[key], image.wide[key]
            for op in ("%", "/"):
                yield (f"    · exact ⟨_, .limb {quote(key)} (fun v => v {op} modulus) (by decide +kernel) "
                       f"(by intro s valid; change (s.current {lo}+modulus*s.current {hi}) {op} modulus = _; "
                       f"have low := valid {lo} (by decide); simp only [modulus,Nat.reducePow] at low ⊢; omega)⟩")
        elif pair := packed.get(key):
            yield (f"    · exact ⟨_, .packed {quote(key)} {quote(pair.high)} {pair.bits} {pair.bias}"
                   " (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => rfl)⟩")
        else:
            yield f"    · exact ⟨_, .direct {quote(key)} (by decide +kernel) (fun _ => rfl)⟩"


def decode_formula(image, t):
    """Render a validated decoder against the original storage snapshot."""
    if t[0] == "lit":
        return str(t[1])
    if t[0] == "scalar":
        return auto_pack.decoded(image, t[1])
    op = {"add": "+", "sub": "-", "mul": "*", "div": "/"}[t[0]]
    return "(" + decode_formula(image, t[1]) + op + decode_formula(image, t[2]) + ")"


def render_layout(d, image):
    """Render only validated locations and formulas from a checked image."""
    fields = set(image.slots) | {p.high for p in image.packing}
    lows = {p.low: p.radix for p in image.packing}
    locations = [f"({quote(k)}, .wide {i} {image.wide[k]})" if k in image.wide else
                 f"({quote(k)}, .low {i} {lows[k]})" if k in lows else f"({quote(k)}, .direct {i})"
                 for k, i in image.slots.items()]
    for p in image.packing:
        locations.append(f"({quote(p.high)}, .derived (fun s => {auto_pack.decoded(image, p.high)}))")
    for k, tree in image.derived.items():
        rhs = decode_formula(image, formula(tree, fields))
        locations.append(f"({quote(k)}, .derived (fun s => {rhs}))")
    # BankLayout records the names in source order, with independent bases.
    for name in d.get("fields", ()):
        tag = 1 + image.banks.index(name)
        locations.append(f"({quote(name)}, .bank {tag << 160})")
    return seq(locations)


def quotient_guard(method, *, sum_only=False):
    # A local choice must remain defined even if its value is discarded.
    # Consult the checked source instead of looking for a surviving DIV.
    return any(op == "check" and t[0] == "div" and (not sum_only or t[2][0] == "add")
               for op, _, t in rules(unconditional(method["body"])))


def header(raw, data, image, closed, *, leaves=True, indexed=False):
    d = data["ast"]["contract"]
    ms = d["methods"]
    if (any(quotient_guard(m) for m in ms)
            or any(block in image.runtime for block in (fm.WIDE, fm.GE, fm.SUM_DOWN))):
        yield "import Hence.IR.Auto.FullMathCode"
    if b"\x81\x5f\x19\x04\x10\x02" in image.runtime:
        yield "import Hence.IR.Auto.Word"
    if image.packing or any(op in (0x16, 0x1b, 0x1c) for op in opcodes(image.runtime, min(image.starts))):
        yield "import Hence.IR.Auto.Power"
    layout = render_layout(d, image)
    if image.mode not in ("linear", "compact", "fused", "local", "grouped"):
        yield "import Hence.IR.Auto.Indexed"
    if image.mode == "grouped":
        yield "import Hence.IR.Auto.Grouped"
    if auto_parameter.batch(data):
        yield "import Hence.IR.Auto.Batch"
    elif "constructor" in data:
        yield "import Hence.IR.Auto.Parameter"
    if d["events"]:
        yield "import Hence.IR.Auto.Events"
    else:
        yield "import Hence.IR.Auto.Payload"
    if leaves:
        yield LEAF_IMPORT
    if image.replay:
        yield auto_instruction.IMPORT
    yield """import Hence.IR.Auto.Deploy
import Hence.IR.Auto.Footprint
import Hence.IR.Auto.Extension
import Hence.IR.Auto.Compact
import Hence.IR.Auto.Arguments

namespace Hence.Generated
open EVM IR IR.Auto DSL
attribute [local irreducible] Refines Meets
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false"""
    yield f"def source : List Nat := {seq(raw)}"
    yield f"def code : Bytes := {seq(image.runtime)}"
    yield f"def layout : Layout := {layout}"
    if any(coefficients(d)):
        yield "attribute [local simp ↓] literalProduct"
    yield from model(d, data.get("constructor"), closed=closed, indexed=indexed)
    ids = range(len(ms))
    rows = seq(f".k{j}" for j in ids)
    keys = " | ".join(f"k{j}" for j in ids)
    entries = "\n".join(f"  | .k{j} => ⟨{tag}, {pc}⟩"
                        for j, (tag, pc) in enumerate(zip(data["selectors"], image.entries)))
    methods = "\n".join(f"  | .k{j} => m{j}" for j in ids)
    mode = "." + image.mode if isinstance(image.mode, str) else f".divisor {image.mode}"
    yield f"""
inductive KeyId | {keys} deriving DecidableEq
def rows : List KeyId := {rows}
def entry : KeyId → Bucket.Method
{entries}
def selected : KeyId → Method
{methods}
"""
    if image.mode in ("linear", "compact", "fused", "local", "grouped"):
        router = "Linear" if image.mode == "linear" else "Auto.Compact"
        if image.mode == "grouped":
            router = "Auto.Preload" if image.preload else "Auto.Grouped"
        yield f"def dispatch : {router} KeyId spec code where"
        if image.mode in ("fused", "local", "grouped"):
            yield f"  consume := fun k => decide (k = .k{image.terminal})"
        if image.mode in ("compact", "fused", "local", "grouped"):
            if image.mode == "local":
                yield "  pay := true"
            elif image.mask:
                yield "  mask := true"
            elif image.uniform:
                yield f"  floor := {4 + 32*len(ms[0]['inputs'])}"
                if prefix := image.preload:
                    literal = f"some {prefix[1]}" if len(prefix) == 5 else "none"
                    yield f"  cache := ⟨{prefix[-2]}, {literal}⟩"
            # Aliased arms may share a landing pad. Read the PUSH4 tags
            # from the dispatch chain itself. Lean verifies both the
            # permutation and every byte, including each destination.
            if image.filter_value:
                yield "  filterValue := true"
                base = 8
            elif image.precheck:
                yield "  early := true"
                base = 9 + len(image.preload) + 5
            elif image.uniform or image.mask:
                at = 11 + len(image.preload) if image.uniform else 6
                rule = {b"\x1b": "odd", b"\x1c": "high"}.get(image.runtime[at:at+1])
                if rule:
                    yield f"  rule := .{rule}"
                base = at + (1 if rule else 2)
            else:
                base = 5 if image.mode == "local" else 9
            by_tag = {t: j for j, t in enumerate(data["selectors"])}
            order = []
            filtered = image.filter_value
            for idx in range(len(ms)):
                if image.mode == "grouped" and image.runtime[base:base+1] == b"\x60":
                    if image.runtime[base+2:base+5] == b"\x36\x11\x02":
                        filtered = True
                        base += 5
                    else:
                        base += 7
                if idx == len(ms)-1:
                    break
                tag = int.from_bytes(image.runtime[base+2:base+6], "big")
                order.append(by_tag.get(tag, 0))
                base += 10
            if filtered:
                yield "  filterSizes := true"
            order.append(image.terminal)
            if order == list(range(len(ms))):
                yield """  order := rows
  same := by intro k; rfl"""
            else:
                yield f"""  order := {seq(f'.k{j}' for j in order)}
  same := by intro k; cases k <;> {closed}"""
        yield f"""  rows := rows
  entry := entry
  method := selected
  fail := {image.reject}
  header := by {closed}"""
    else:
        yield f"""def dispatch : Auto.Indexed KeyId spec code where
  rows := rows
  entry := entry
  method := selected
  mode := {mode}
  fail := {image.reject}
  fixed := rfl"""
    yield f"""  unique := uniqueTags entry rows (by intro k; cases k <;> {closed})
  selectors := by intro k; cases k <;> {closed}
  checked := by {closed}
  bounded := by {closed}
  reject := by {closed}"""
    if leaves and image.mode not in ("compact", "fused", "local", "grouped"):
        yield f"  gates := by intro k; cases k <;> apply Leaf.checkGate <;> {closed}"
    elif image.mode != "grouped":
        yield f"  gates := by intro k; cases k <;> {closed}"
    yield f"""  valid := by {closed}
  methods := rfl
  names := by intro k; cases k <;> {closed}
"""
    jump = "rejectDestination dispatch.reject" if image.replay else f"by {closed}"
    yield f"theorem jump : {image.reject} ∈ jumpdests code := {jump}"
    if image.replay and image.replay.trivial:
        yield "theorem invariantClear (s : DSL.State) : spec.invariant s := by simp [spec, Contract.invariant]"


def argument(n):
    return f"param{n}"


def load(n):
    return f"(read 32 (i.data.drop {4+32*n}))"


WIDTH = {"uintHi": 256, "uintLo": 256, "uint": 256, "address": 160, "bool": 1}


def tuple_args(m):
    return "uintHi" in m["inputs"]


def checks(m):
    return [(n, WIDTH[ty]) for n, ty in enumerate(m["inputs"]) if WIDTH[ty] != 256]


def binders(lemma, m, proofs, facts):
    args = [f"param{n}" for n in range(len(m["inputs"]))]
    actuals = [f"a{n}" for n in range(len(args))]
    formals = [f"(a{n} : param{n} < 2^{WIDTH[ty]})" for n, ty in enumerate(m["inputs"])]
    if args:
        proofs.append(f"theorem {lemma} (s : Storage.State) (e : Storage.Env) ({' '.join(args)} : Nat)")
    else:
        proofs.append(f"theorem {lemma} (s : Storage.State) (e : Storage.Env)")
    proofs.append("    (good : Good spec layout s)")
    for name, pred in facts:
        if name is None:
            continue
        actuals.append(name)
        formals.append(f"({name} : {pred})")
    return args, actuals, formals


def owner_comparison(pred):
    # The two operands can occur in either order after stack scheduling.
    return re.search(r"flag \((e\.caller|param\d+) = (e\.caller|param\d+)\)", pred)


ENTITY_SIMP = ("Expr.eval, bind, Option.bind, pure, -Nat.reduceEqDiff, "
               "state, layout, banks, List.filterMap, List.lookup")


def hypotheses(image, facts, proofs, method):
    proofs.append("  have inv := good.2")
    if not (image.replay and image.replay.trivial):
        proofs.append("  simp [spec, Contract.invariant, Invariant.holdsAt, Ty.fits, Expr.eval, state, layout, List.lookup, bind, Option.bind, pure] at inv")
    proofs.append(f"  have word : modulus = {2**256} := rfl")
    for slot in (*image.slots.values(), *image.wide.values()):
        proofs.append(f"  have v{slot} := good.1 {slot} (by decide)")
    owners = ["e.caller", *(argument(n) for n, ty in enumerate(method["inputs"]) if ty == "address")]
    for i, _ in enumerate(image.banks, 1):
        for j, owner in enumerate(owners):
            proofs.append(f"  have field{i}_{j} := good.1 ({i << 160}+{owner}) (by omega)")
    if image.totals:
        proofs.extend(auto_totals.entry(image, owners))
    for i, test in enumerate(image.individual):
        for j, owner in enumerate(owners):
            fact = f"bound{i}_{j}"
            proofs.append(f"  have {fact} := good.2.2 {test} (by simp [spec]) {owner} (by omega)")
            proofs.append(f"  simp [{ENTITY_SIMP}, *] at {fact}")
    for name, pred in facts:
        if name is None:
            proofs.append("  " + pred)
        else:
            if pred.endswith(("/modulus) = 0", "/modulus) ≠ 0")):
                # The high word controls this branch. On the zero exit
                # the low word equals the complete mathematical result.
                proofs.append(f"  simp only [ne_eq, Nat.div_eq_zero_iff_lt (show 0 < modulus by decide)] at {name}")
                if pred.endswith(" = 0"):
                    proofs.append(f"  have {name}Low := Nat.mod_eq_of_lt {name}")
                continue
            if "|||" in pred:
                algebra = ", ← Nat.add_eq_zero_iff" if pred.startswith("(flag ((") and quotient_guard(method, sum_only=True) else ""
                proofs.append(f"  simp only [ne_eq, Proof.flag_zero, Nat.or_eq_zero_iff, Decidable.not_not{algebra}] at {name}")
                continue
            if "modulus*" in pred:
                proofs.append(f"  simp only [word] at {name}")
            if pred.startswith("(((flag ") and "%modulus" in pred:
                proofs.append(f"  simp (disch := omega) only [ne_eq, productFits] at {name}")
                proofs.append(f"  have {name}Rev := {name}")
                proofs.append(f"  rw [Nat.mul_comm] at {name}Rev")
                continue
            modular = "%" in pred.replace("%modulus", "")
            if modular:
                proofs.append(f"  try simp [flag, ne_eq, exactMod] at {name}")
            elif "flag" in pred and not re.search("[A-Za-z]", pred.replace("flag", "")):
                # A literal guard may make the arm unreachable. Preserve its
                # arithmetic contradiction for omega instead of closing the
                # goal before the remaining segment tactics are emitted.
                proofs.append(f"  simp only [ne_eq, Proof.flag_zero, Decidable.not_not, -eq_self] at {name}")
                continue
            elif "flag" in pred:
                proofs.append(f"  simp [flag] at {name}")
            arithmetic_eq = ("flag" in pred and " = " in pred.replace(" = 0", "")
                             and any(c in pred for c in "+-*/"))
            arithmetic_eq |= modular
            # An owner comparison can appear as EQ, ISZERO EQ, or a
            # negated jump. Underfunding inspects every pair of updates
            # in both directions, regardless of the stack operand order.
            owner_eq = image.banks and owner_comparison(pred)
            if pred.endswith(" = 0)) = 0") or arithmetic_eq or owner_eq:
                # EQ can put either operand first. Keep both orientations of
                # the test and preserve arithmetic information for omega
                # without simp rewriting x indefinitely in x = (x / d) * d.
                proofs.append(f"  try have {name}Rev := Ne.symm {name}")
                if arithmetic_eq:
                    proofs.extend([
                        "  try",
                        f"    have {name}Pos := eq_true {name}",
                        f"    have {name}Rev := eq_true (Eq.symm {name})",
                        f"    have {name}Lo := Nat.le_of_eq {name}",
                        f"    have {name}Hi := Nat.le_of_eq (Eq.symm {name})",
                        f"    clear {name}",
                    ])


class Arithmetic:
    """One word-equivalence lemma per straight-line segment of the input code.

    Keep omega away from EVM frames, calldata, and the chain of execution
    witnesses. The only branch assumptions are those already reached when
    entering this segment. All other facts are proof attempts.
    """
    def __init__(self, j, pc, m, image, facts):
        self.name = f"arithmetic{j}_{pc}"
        self.m = m
        self.image = image
        self.facts = list(facts)
        self.goals = {}
        self.offsets = []

    def emit(self, proofs):
        args, actuals, formals = binders(self.name, self.m, proofs, self.facts)
        if self.image.banks:
            actuals.append("env.1")
            formals.append("(callerBound : e.caller < 2^160)")
        proofs.append("    " + " ".join(formals) + " :")
        proofs.append("    " + " ∧ ".join(f"({t})" for t in self.goals.values()) + " := by")
        if len(self.offsets) == len(self.goals):
            # Address + bank base cannot depend on storage or conservation
            # bounds. Only the owner widths and word modulus are needed.
            proofs.append(f"  have word : modulus = {2**256} := rfl")
            proofs.extend(f"  {fact}" for fact in self.offsets)
        else:
            hypotheses(self.image, self.facts, proofs, self.m)
        names = ", ".join(self.goals)
        call = " ".join([self.name, "s", "e", *args, "good", *actuals])
        if len(self.goals) > 1:
            proofs.append(f"  exact ⟨{names}⟩")
            return f"  obtain ⟨{names}⟩ := {call}"
        proofs.append(f"  exact {names}")
        return f"  have {names} := {call}"


def guard_cases(guards, image, code):
    """Prove early exits by splitting a still undecided source comparison.

    Derive candidate cases from the DSL alone. Never assume that runtime
    branches are ordered like the source, or that two reasons agree.
    """
    slots = image.slots
    # A check over several arguments can fail before reading the first
    # accumulator. Split its source comparison against the actual layout.
    early = next((op for op in code if op in (0x54, 0x57)), None) == 0x57

    def term(x):
        op, v, *_ = x
        if op == "arg":
            return argument(v)
        if op == "scalar" and v in slots:
            return f"(s.current {slots[v]})"
        if op == "sender":
            return "e.caller"
        if op in ("lit", "addr", "boolean"):
            return str(int(v))

    # Cases are needed only for a storage comparison with a later test
    # of calldata in the same error group. Match on syntax as a heuristic;
    # Lean still checks the failure and every payload word in each branch.
    deferred, cases = set(), []
    for test, (_, why) in reversed(guards.items()):
        if len(test) != 3:
            continue
        op, a, b = test
        if (early and op in ("le", "lt") and a[0] == "arg" and b[0] == "sub"
                and b[1][0] == "lit" and b[2][0] == "scalar" and why in deferred):
            field = b[2][1]
            if field in slots or any(p.high == field for p in image.packing):
                cmp = "≤" if op == "le" else "<"
                cases.append(f"{term(a)} {cmp} {term(b[1])} - {auto_pack.decoded(image, field)}")
        if any(x[0] == "scalar" for x in test[1:]):
            if test[0] in ("lt", "le", "eq", "ne") and term(test[1]) and term(test[2]) and why in deferred:
                sym = {"lt": "<", "le": "≤", "eq": "=", "ne": "="}[test[0]]
                cases.append(f"{term(test[1])} {sym} {term(test[2])}")
        elif any(x[0] == "arg" for x in test[1:]):
            deferred.add(why)
    return cases[::-1]


def simple_return(j, m, image, pc, closed):
    """Propose the shared replay lemma only for a minimal PUSH[n], optional
    SLOAD and exact word return. Lean checks the region against the original
    image, and the result against the original method in the full layout.
    """
    code = image.runtime
    if m["body"] or m["output"] == "unit" or pc >= len(code):
        return
    width = code[pc] - 0x5f
    if not 0 <= width <= 32:
        return
    end = pc + width + 1
    n = int.from_bytes(code[pc+1:end], "big")
    if (n.bit_length()+7)//8 != width:
        return
    term = expr(m["result"])
    suffix = b"\x5f\x52\x59\x5f\xf3"
    constant = term[0] in ("lit", "addr", "boolean") or auto_probe.value(term, ()) is not None
    if constant and code.startswith(suffix, end):
        lemma, value, state, match = "value", n, "s", "rfl rfl"
    elif (term[0] == "scalar" and isinstance(term[1], str) and m["output"] == "uint"
          and not image.packing and not image.derived and code.startswith(b"\x54" + suffix, end)):
        lemma, value, state = "slot", f"(s.current {n})", f"(s.touch {n})"
        match = (f"(Leaf.direct {n} {quote(term[1])} good.1 (by decide) rfl rfl rfl) "
                 "(Durable.same (by trivial) rfl)")
    else:
        return
    proof = [f"  have paid := Leaf.{lemma} {n} start (by {closed}) (by simp)",
             f"  have receipt : Settles code i e s m{j} (.success {value}) {state} spec.errors := "
             "⟨rfl,fun _ => rfl,_,paid⟩"]
    if image.fees:
        proof.append(f"  refine namedPaid dispatch.valid (dispatch.names .k{j}) env good ?_ "
                     "(.done paid (by decide +kernel))")
    proof.append(f"  exact Leaf.readOnly good accepted receipt rfl {match} rfl")
    return proof


def screen(j, m, image, closed):
    pc = image.starts[j]
    inputs = seq(load(a) for a in range(len(m["inputs"])))
    tests = checks(m)
    if tests or tuple_args(m):
        pairs = seq(f"({4+32*k}, {bits})" for k, bits in tests)
        yield f"""theorem screen{j} : Screen code m{j} {pc} {image.reject} {pairs} where
  complete := by
    intro i
    change m{j}.toSignature.accepts {inputs} = true ↔ _
    simp [m{j}, Signature.accepts, List.zip, Ty.fits, Fits, uintArg, -Nat.reducePow]
  code := by {closed}
  exit := dispatch.reject
  budget := by {closed}
"""


def execution(j, m, image, proofs, contract, error_tags, tactics, *, source=None, leaves=True):
    closed = tactics.closed
    pc = image.starts[j]
    stack = []
    inputs = seq(load(a) for a in range(len(m["inputs"])))
    handler = "Handler"
    if image.mode == "compact" or (image.mode in ("fused", "local", "grouped") and j != image.terminal):
        handler = "Auto.Compact.Handler"
        stack.append("(Region.sig i)")
    extra, cached = "", None
    if prefix := image.preload:
        if (prefix[-2] not in range(4, 4+32*len(m["inputs"]), 32)
                or any(ty != "uint" for ty in m["inputs"])):
            raise ValueError("invalid shared ABI argument")
        cached = (prefix[-2]-4)//32
        stack.append(load(cached))
        if len(prefix) == 5:
            stack.append(str(prefix[1]))
        handler = "Auto.Preload.Handler"
        extra = f" dispatch.cache {str(j == image.terminal).lower()}"
    tests = checks(m)
    yield from screen(j, m, image, closed)
    spec = f"{handler} spec code layout m{j} {pc}{extra}"
    result = f"∃ t r, Refines spec layout code m{j} i e s t r"
    if image.fees:
        spec = (f"Handles spec code layout (Costed spec layout code fees) m{j} "
                f"{pc} (fun i => {seq(stack)})")
        result = f"Named spec layout code m{j} i e s ∧ Affordable code i e s {image.fees[j]}"
    yield f"""theorem arm{j} : {spec} := by
  intro i e s env good accepted start
  change Reached code i e s 235 ⟨{pc},{seq(stack)},[]⟩ s at start
  change {result}"""
    short = leaves and simple_return(j, m, image, pc + 9*len(tests), closed)
    if not short:
        yield f"  have inputs : StaticABI.args m{j} i = {inputs} := rfl"
    if tests or tuple_args(m):
        yield f"  obtain ⟨ranges,start⟩ := screen{j}.clean accepted start (by simp)"
        pc += 9*len(tests)
        yield f"  change Reached code i e s {235+25*len(tests)} ⟨{pc},{seq(stack)},[]⟩ s at start"
    if short:
        yield from short
        return
    prev = 0
    for n, ty in enumerate(m["inputs"]):
        if WIDTH[ty] == 256:
            yield f"  have a{n} := uintArg i {4+32*n}"
        else:
            yield f"  have a{n} : {load(n)} < 2^{WIDTH[ty]} := ranges{'.2'*prev}.1"
            prev += 1
        if n == cached:
            stack[stack.index(load(n))] = argument(n)
        suffix = " start" if n == cached else ""
        yield f"  generalize arg{n} : {load(n)} = param{n} at a{n} inputs{suffix}"
    yield from continuation(j, m, image, proofs, contract, error_tags, tactics, pc, stack, source=source)


def continuation(j, m, image, proofs, contract, error_tags, tactics, pc, stack, *, source=None, prefix=None):
    """Replay the ordinary body, optionally after a proved storage operation."""
    tree = paths(m, lambda leaf: leaf)

    def scoped(leaf):
        hints = Hints(contract, leaf, image.slots, argument)
        hints.quotient_guard = quotient_guard(leaf)
        hints.tactics = tactics
        hints.image = image
        hints.prefix = prefix
        hints.operator_branches = image.banks and (
            contract["addresses"] or any(r["guards"] for r in m["body"]))
        hints.owners = []
        hints.field_owners = {}
        for op, key, _ in rules(leaf["body"]):
            if op in ("assign", "credit", "debit", "unknown", "constrain") and isinstance(key, tuple):
                owner = key[2]
                reference = "e.caller" if owner[0] == "sender" else argument(owner[1])
                owners = hints.field_owners.setdefault(key[1], [])
                if reference not in owners:
                    owners.append(reference)
                if reference not in hints.owners:
                    hints.owners.append(reference)
        hints.returned = None
        return hints

    def segment(node, facts, pc, stack, st, path):
        if isinstance(node, Split):
            # Hints from a require in one arm are unavailable before its test.
            base = dict(m, body=[])
            hints = scoped(base)
            hints.events = []
            hints.cases = []
            hints.errors = bool(contract["errors"])
            if not any(r["guards"] for r in m["body"]):
                # Before the first alias comparison a debit can fail no
                # matter which credits coincide with the paying owner.
                owners = scoped(m).owners
                for op, key, _ in rules(m["body"]):
                    if op == "debit" and isinstance(key, tuple):
                        payer = "e.caller" if key[2][0] == "sender" else argument(key[2][1])
                        hints.cases = [f"{owner} = {payer}" for owner in owners if owner != payer]
                        break
            def descend(taken, *args):
                return segment(node.on if taken else node.off, *args)
            yield from walk(j, base, image, proofs, hints, facts, pc, stack, st, path,
                            split=descend)
            return
        hints = scoped(node)
        guards = preconditions(list(rules(node["body"])))
        reasons = (r for _, r in guards.values() if r is not None)
        hints.errors = bool(contract["errors"])
        tags = {d["name"]: tag for d, tag in zip(contract["errors"], error_tags, strict=True)}
        hints.typed = {tags[r.name]: r for _, r in guards.values() if r is not None}
        hints.cases = guard_cases(guards, image, opcodes(image.runtime, pc))
        decls = {d["name"]: d for d in contract["events"]}
        hints.events = [decls[e.name] for op, e, _ in rules(node["body"]) if op == "emit"]
        yield from walk(j, node, image, proofs, hints, facts, pc, stack, st, path, reasons)
        if source and hints.returned is not None:
            auto_probe.check(source, contract, j, image.runtime, hints.returned)

    yield from segment(tree, [], pc, stack, "s", "start")


def opcodes(code, pc=0):
    while pc < len(code):
        op = code[pc]
        yield op
        pc += op-0x5e if 0x60 <= op <= 0x7f else 1


def starts_pair(code, pc, *, modulo=False):
    """A candidate first flag followed by another comparison and OR.

    Skip PUSH payloads. This is a proof hint only. The Lean script checks all
    opcodes, the actual value in each operand and the taken edge separately.
    """
    if code[pc:pc+1] == b"\x15":
        return False
    second = False
    depth = 0
    for op in opcodes(code, pc):
        if op in (0x00, 0x52, 0x55, 0x56, 0x57):
            return False
        if op == 0x17:
            return second and (not modulo or depth == 1)
        if modulo:
            # A MOD, AND or SHR is a zero test only if it reaches the
            # lower input of OR intact. An arithmetic use instead consumes
            # the result before any subsequent condition.
            if 0x5f <= op <= 0x8f:
                depth += 1
            elif 0x90 <= op <= 0x9f:
                index = op - 0x8f
                if depth in (0, index):
                    depth = index - depth
            elif op in (1, 2, 3, 4, 6, 0x10, 0x11, 0x14, 0x16, 0x1b, 0x1c):
                if depth < 2:
                    return False
                depth -= 1
            elif op not in (0x35, 0x54, 0x15, 0x19) or depth == 0:
                return False
        second |= op in (0x06, 0x10, 0x11, 0x14, 0x15, 0x1c)
    return False


def capacity_jump(code, pc):
    """Recognize an ADD feeding a shifted-OR guard and a direct branch."""
    if (pc < 1 or pc+7 >= len(code) or code[pc-1:pc+5] != b"\x81\x01\x80\x82\x17\x60"
            or code[pc+6] != 0x1c):
        return False
    width = code[pc+7] - 0x5f
    return 1 <= width <= 2 and code[pc+8+width:pc+9+width] == b"\x57"


def walk(j, m, image, proofs, hints, facts, pc, stack, st, path, reasons=None, *,
         failure=None, via=None, pending=None, split=None):
    """Replay one forward segment. Only a taken guard enters a payload block."""
    closed = hints.tactics.closed
    math, static, joined = None, False, None
    capacity = None
    code = image.runtime
    while True:
        op = 0 if pc == len(code) else code[pc]
        if failure is not None:
            if op == 0x63 and code[pc+5:pc+7] == b"\x59\x52":
                # Order of early exits can differ from declaration order.
                # Use the selector in the actual handler as a proof hint.
                # Auto.typed still checks the block and Meets its priority.
                tag = int.from_bytes(code[pc+1:pc+5], "big")
                failure = hints.typed.get(tag, failure)
                n = len(failure.inputs)
                decl = error(failure.name, failure.inputs)
                block = (image.replay.error(proofs, pc, decl, n, closed) if image.replay else
                         f"(by simp only [List.length_cons, List.length_nil]; {closed})")
                prefix = "obtain ⟨failed,priced⟩ := Auto.typedCosted" if image.fees else "have failed := Auto.typed"
                yield (f"  {prefix} (m := m{j}) (errors := spec.errors) {decl} "
                       f"{seq(stack[:n])} {seq(stack[n:])} {path} "
                       f"{block} "
                       f"(by {closed}) rfl (by simp)")
                yield from finish(j, m, image, proofs, facts, hints, "typed", "s", (failure, stack[:n]), "  ")
                return
            if op in (0, 0x52, 0x55, 0x57):
                raise ValueError("expected a terminating typed guard")
        elif hints.events and (op == 0x59 or (op == 0x7f and code[pc+33:pc+35] == b"\x5f\x5f")):
            yield from emit_logs(j, m, image, proofs, hints, facts, stack, st, path, static, pc)
            return
        nxt, cost = pc+1, 3
        hyp = f"p{pc}"
        # Recover arithmetic from actual opcodes and the current stack.
        # The layout can never supply the amount of a shift or the mask.
        shifted = None
        if op in (0x1b, 0x1c):
            if not stack[0].isdigit() or int(stack[0]) >= 256:
                raise ValueError("shift expects a literal bit count below 256")
            if not (op == 0x1c and stack[1].isdigit()):
                k = int(stack[0])
                stack[0] = str(1 << k)
                shifted, op = ("tickLeft", 2) if op == 0x1b else ("tickRight", 4)
                if op == 4:
                    stack[:2] = stack[1::-1]
        if code.startswith((fm.GE, fm.START, fm.WIDE, fm.SUM_DOWN, fm.SUM_UP), pc):
            arith = Arithmetic(j, pc, m, image, facts)
            if via is not None:
                arith.name += f"_via{via}"

            def require(label, pred, proof="omega"):
                name = f"{label}{pc}"
                arith.goals[name] = pred
                arith.facts.append((None, f"have {name} : {pred} := by {proof}"))
                return name

            if code.startswith((fm.SUM_DOWN, fm.SUM_UP), pc):
                a, b, n = stack[:3]
                up = code.startswith(fm.SUM_UP, pc)
                block = fm.SUM_UP if up else fm.SUM_DOWN
                d = f"({a}+{b})"
                total = f"({n}+{d}-1)" if up else n
                q = f"({total}/{d})"
                ha = require("wa", f"{a} < modulus")
                hb = require("wb", f"{b} < modulus")
                hn = require("wn", f"{n} < modulus")
                pos = require("positive", f"0 < {d}")
                yield arith
                rule = "sumUp" if up else "sumDown"
                extra = f" {pos}" if up else ""
                yield (f"  have {hyp} := FullMath.{rule} {path} (by {closed}) (by simp) "
                       f"{ha} {hb} {hn}{extra}")
                stack[:3] = [q]
                facts.append((None, f"have sumPos{pc} : 0 < {d} := by omega"))
                facts.append((None, f"have sumNz{pc} := Nat.ne_of_gt sumPos{pc}"))
                if up:
                    facts.append((None, f"have sumFits{pc} := FullMath.ceilBound {n} sumPos{pc}"))
                else:
                    facts.append((None, f"have sumFits{pc} := Nat.div_le_self {n} {d}"))
                nxt = pc + len(block)
            elif code.startswith(fm.WIDE, pc):
                x, y = stack[:2]
                hx = require("wx", f"{x} < modulus")
                hy = require("wy", f"{y} < modulus")
                yield arith
                ops = ",".join(["rfl"]*len(fm.WIDE) + ["trivial"])
                yield f"  have {hyp} := {path}.fixed (Wide.widePath ⟨{ops}⟩ {x} {y} (by simp))"
                yield f"  rw [Wide.high_eq {hx} {hy}] at {hyp}"
                n = f"({x}*{y})"
                stack[:2] = [f"({n}/modulus)", f"({n}%modulus)"]
                facts.append((None, f"have low{pc} : {n}%modulus < modulus := Nat.mod_lt _ (by decide)"))
                facts.append((None, f"have high{pc} : {n}/modulus < modulus := by "
                              f"rw [← Wide.high_eq (show {x} < modulus by omega) (show {y} < modulus by omega)]; "
                              "exact Nat.mod_lt _ (by decide)"))
                nxt = pc + len(fm.WIDE)
            elif code.startswith(fm.GE, pc):
                k, n, h, l = stack[:4]
                a = require("loA", f"{n} < modulus")
                b = require("loB", f"{l} < modulus")
                yield arith
                ops = ",".join(["rfl"]*len(fm.GE) + ["trivial"])
                yield f"  have {hyp} := {path}.fixed (Wide.gePath ⟨{ops}⟩ {k} {n} {h} {l} (by simp))"
                yield f"  rw [FullMath.geFlag {a} {b}, Nat.mul_comm {k} modulus, Nat.mul_comm {h} modulus] at {hyp}"
                stack[:4] = [f"(flag (modulus*{k}+{n} ≤ modulus*{h}+{l}))"]
                nxt = pc + len(fm.GE)
            else:
                pair = code.startswith(fm.START + fm.HIGH, pc)
                block = fm.block(pair)
                round_up = code.startswith(block, pc)
                if not round_up:
                    block = fm.block(pair, round_up=False)
                    if not code.startswith(block, pc):
                        raise ValueError("unrecognized full-width division sequence")
                x, y, d = stack[:3]
                n = f"({x}*{y})"
                q = f"(FullMath.rounded {n} {d})" if round_up else f"({n}/{d})"
                hints.rounded_terms[pc] = q, d
                hx = require("wx", f"{x} < modulus")
                hy = require("wy", f"{y} < modulus")
                hd = require("wd", f"{d} < modulus")
                pos = require("positive", f"0 < {d}")
                if not pair:
                    # A bound on the ceiling also bounds the floor.
                    to_ceil = "" if round_up else (
                        f"apply Nat.lt_of_le_of_lt (show {q} ≤ FullMath.rounded {n} {d} "
                        "from Nat.le_add_right _ _); ")
                    fit = require("small", f"{q} < modulus",
                                  to_ceil + f"apply (FullMath.fits {pos}).mpr; first "
                                  "| exact FullMath.scaleDown (by omega) (by omega) "
                                  "| rw [Nat.mul_comm]; exact FullMath.scaleDown (by omega) (by omega) "
                                  "| omega")
                    facts.extend(arith.facts[len(facts):])
                yield arith
                arg = f"(by {closed}) (by simp)"
                yield f"  have {hyp} := FullMath.start {path} {arg} {pos}"
                if pair:
                    yield f"  have {hyp} := FullMath.keepHigh {hyp} {arg} {hx} {hy}"
                yield f"  have {hyp} := FullMath.prepare {hyp} {arg}"
                for r in range(8):
                    yield f"  have {hyp} := FullMath.refineInv (n := {r}) {hyp} {arg}"
                args = f"(x := {x}) (y := {y}) (d := {d})"
                divide_path = "divide" if round_up else "down"
                yield f"  have {hyp} := FullMath.{divide_path} {args} {hyp} {arg} {hx} {hy} {hd} {pos}"
                if round_up and pair:
                    yield f"  have {hyp} := FullMath.both {args} {hyp} {arg} {hx} {hy}"
                elif round_up:
                    yield f"  have {hyp} := FullMath.up (n := {n}) (d := {d}) {hyp} {arg} {fit}"
                elif not pair:
                    yield f"  rw [Nat.mod_eq_of_lt {fit}] at {hyp}"
                stack[:3] = [f"({q}%modulus)", f"({q}/modulus)"] if pair else [q]
                if pair:
                    high = "boundedHigh" if round_up else "floorHigh"
                    facts.append((None, f"have low{pc} : {q}%modulus < modulus := Nat.mod_lt _ (by decide)"))
                    facts.append((None, f"have high{pc} : {q}/modulus < modulus := FullMath.{high} (by omega) (by omega)"))
                    facts.append((None, f"have joined{pc} := Nat.mod_add_div {q} modulus"))
                band = "band" if round_up else "floorBand"
                facts += [(None, f"have band{pc} := FullMath.{band} (n := {n}) (d := {d}) (by omega)"),
                          (None, f"have lower{pc} := band{pc}.1"), (None, f"have upper{pc} := band{pc}.2")]
                if round_up and hints.local:
                    # Local minima expand to a biased quotient. Connect that
                    # spelling to the exact remainder-based FullMath result.
                    facts.append((None, f"have localCeil{pc} : ({n}+{d}-1)/{d} = {q} := by "
                                  "apply (Nat.div_eq_iff (by omega)).mpr; omega"))
                nxt = pc + len(block)
            cost = math = None
        elif shifted == "tickLeft" and stack[1].isdigit() and image.banks:
            # Evaluate the shift from the two actual stack words. It is
            # checked independently of the expected layout and owner.
            literal = stack[1]
            stack[:2] = [str((int(stack[0]) * int(literal)) % (1 << 256))]
            yield f"  have {hyp} := tickLeft {path} (by rfl) (by decide) (by simp)"
            yield f"  rw [show ((2:Nat)^{k}*{literal})%modulus = {stack[0]} by {closed}] at {hyp}"
            cost = None
        elif op == 0x56:
            # Each incoming edge keeps its own stack, storage and facts.
            # Restrict traversal to forward edges even on untrusted images.
            dest = int(stack[0]) if stack and stack[0].isdigit() else -1
            if not nxt < dest < len(code) or code[dest] != 0x5b:
                raise ValueError("expected a forward jump to JUMPDEST")
            stack.pop(0)
            nxt, cost = dest, 8
        elif op == 0x5b:
            cost = 1  # shared guard encoder or write suffix
        elif 0x5f <= op <= 0x7f:
            nxt += op-0x5f
            stack.insert(0, str(int.from_bytes(code[pc+1:nxt], "big")))
            cost = 2 if op == 0x5f else 3
        elif op == 0x50 and stack:
            stack.pop(0)
            cost = 2
        elif 0x80 <= op <= 0x8f:
            stack.insert(0, stack[op-0x80])
        elif 0x90 <= op <= 0x9f:
            depth = op - 0x8f
            stack[0], stack[depth] = stack[depth], stack[0]
        elif op == 0x33:
            stack.insert(0, "e.caller")
            yield f"  have {hyp} := Auto.caller {path} (by rfl) (by simp)"
            cost = None
        elif op == 0x35:
            n = (int(stack[0])-4) // 32
            if n not in range(len(m["inputs"])):
                raise ValueError("invalid argument load")
            stack[0] = argument(n)
            yield f"  have {hyp} := {step(image, pc, path, 3, nxt, [load(n)]+stack[1:])}"
            yield f"  rw [arg{n}] at {hyp}"
            cost = None
        elif op == 0x54:
            slot = stack[0]
            # Predict the most recent syntactically matching write. For
            # address-indexed keys the kernel must also rule out aliases
            # with any intervening stores before using this value.
            prior = st
            stack[0] = hints.stored.get(slot, f"(s.current {slot})")
            st = f"({st}.touch {slot})"
            yield f"  have {hyp} := {path}.load (by rfl) (by simp)"
            if hints.stored and image.banks:
                yield f"  have read{pc} : {prior}.current {slot} = {stack[0]} := by"
                yield "    have callerBound := env.1"
                yield "    simp [-Nat.reduceEqDiff, Storage.State.store, Storage.State.touch]"
                yield "    all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
                yield "    all_goals omega"
                yield f"  rw [read{pc}] at {hyp}"
            cost = None
        elif op == 0x55:
            slot, value = stack[:2]
            del stack[:2]
            if not static:
                yield "  by_cases hs : e.static = true"
                yield f"  · have failed := {path}.staticWrite (by rfl) hs"
                yield from finish(j, m, image, proofs, facts, hints, "static", "s", None, "    ")
                yield "  have writable : e.static = false := by simpa using hs"
                static = True
            yield f"  have {hyp} := {path}.store (by rfl) writable (by simp)"
            st = f"({st}.store e {slot} {value})"
            hints.stored[slot] = value
            cost = None
        elif op == 0x1c:
            stack[:2] = [str(int(stack[1]) >> int(stack[0]))]
        elif op == 0x16:
            for n, v in enumerate(stack[:2]):
                if v.isdigit() and (int(v)+1).bit_count() == 1:
                    break
            else:
                raise ValueError("AND expects a literal low mask")
            k = int(v).bit_length()
            x = stack[1-n]
            stack[:2] = [f"({x}%{1 << k})"]
            if not image.packing:
                hints.terms[stack[0]] = "mod", hints.lookup(x), ("lit", 1 << k)
            rule = "tickMaskRight" if n else "tickMask"
            yield f"  have {hyp} := {rule} {k} {path} (by rfl) (by simp)"
            yield f"  rw [show (2:Nat)^{k} = {1 << k} by decide] at {hyp}"
            cost = None
        elif op == 6:
            # Recover MOD from the executed stack alone. The EVM zero case
            # differs from Nat.mod. For variable divisors, prove the
            # positive lower bound from the already executed guards.
            x, y = stack[:2]
            if y == "0":
                raise ValueError("MOD expects a positive divisor")
            proof = "(by decide)"
            if not y.isdigit():
                if math is None:
                    math = Arithmetic(j, pc, m, image, facts)
                    if via is not None:
                        math.name += f"_via{via}"
                    yield math
                proof = f"modNZ{pc}"
                math.goals[proof] = f"{y} ≠ 0"
                math.facts.append((None, f"have {proof} : {y} ≠ 0 := by omega"))
                hint = f"have remLt{pc} := Nat.mod_lt {x} (show 0 < {y} by omega)"
                facts.append((None, hint))
                math.facts.append((None, hint))
            stack[:2] = [f"({x}%{y})"]
            hints.terms[stack[0]] = "mod", hints.lookup(x), hints.lookup(y)
            yield f"  have {hyp} := tickMod {path} (by rfl) {proof} (by simp)"
            cost = None
        elif op == 1 and pending is None and not static and capacity_jump(code, pc):
            # Defer the modulus proof until the shifted OR is consumed.
            # The bytecode gives the width. Only prior facts may justify
            # the pre-existing balance bound, never this branch's result.
            n, x = stack[:2]
            k = code[pc+5]
            math = Arithmetic(j, pc, m, image, facts)
            bound = f"cap{pc}"
            math.goals[bound] = f"{x} < {1<<k}"
            math.facts.append((None, f"have {bound} : {x} < {1<<k} := by omega"))
            yield math
            capacity = (x, n, k, bound)
            stack[:2] = [f"(({n}+{x})%modulus)"]
        elif op == 2 and stack[0].startswith("(flag "):
            # Keep the actual modular boolean product until the branch.
            # productFits recovers a sharp bound from either exit.
            stack[:2] = [f"(({stack[0]}*{stack[1]})%modulus)"]
            cost = 5
        elif op in (1, 2, 3, 4, 0x10, 0x11, 0x14):
            x, y = stack[:2]
            del stack[:2]
            if op < 5:
                # Orient coefficient products in the witness, keeping the bytes
                # and actual EVM operand order untouched.
                commute = (op == 2 and pending is None and y.isdigit()
                           and wide_coefficient(y) and not x.isdigit())
                if commute:
                    x, y = y, x
                t = {1:f"({x}+{y})%modulus", 2:f"({x}*{y})%modulus",
                     3:f"({x}+modulus-{y})%modulus", 4:f"{x}/{y}"}[op]
                cost = 5 if op in (2, 4) else 3
                if op != 4:
                    value = {1:f"{x}+{y}", 2:f"{x}*{y}", 3:f"{x}-{y}"}[op]
                else:
                    value = t
                if pending is None:
                    for hint in hints.add(pc, op, x, y, f"({value})"):
                        facts.append((None, hint))
                        if math is not None:
                            math.facts.append((None, hint))
                if shifted:
                    bits = " (by decide)" if op == 2 else ""
                    yield f"  have {hyp} := {shifted} {path} (by rfl){bits} (by simp)"
                    yield f"  rw [show (2:Nat)^{k} = {1 << k} by decide] at {hyp}"
                    cost = None
                if op != 4 and pending is None:
                    bound = hints.tactics.arithmetic
                    proof = (f"subWord (by {bound}) (by {bound})" if op == 3 else
                             f"Nat.mod_eq_of_lt (by {bound})")
                    if math is None:
                        math = Arithmetic(j, pc, m, image, facts)
                        if via is not None:
                            # Different guards can reach a shared payload block.
                            math.name += f"_via{via}"
                        yield math
                    # Symbolic ADD of a bank base must not expose a 160-bit
                    # recursion counter in Nat.add during kernel conversion.
                    if (op == 1 and image.banks and y.isdigit()
                            and int(y) >= 1 << 160 and not x.isdigit()):
                        value = f"{y}+{x}"
                        proof = f"(Nat.mod_eq_of_lt (by {bound})).trans (Nat.add_comm _ _)"
                        if int(y) <= (1 << 256) - (1 << 160) and (x == "e.caller" or any(
                                ty == "address" and argument(i) == x for i, ty in enumerate(m["inputs"]))):
                            math.offsets.append(f"have exact{pc} : {t} = {value} := {proof}")
                    math.goals[f"exact{pc}"] = f"{t} = {value}"
                    math.facts.append((None, f"have exact{pc} : {t} = {value} := {proof}"))
                    if commute:
                        yield f"  have {hyp} := mulRight {path} (by rfl) (by simp)"
                    elif not shifted:
                        yield f"  have {hyp} := {step(image, pc, path, cost, nxt, ['('+t+')']+stack)}"
                    yield f"  rw [exact{pc}] at {hyp}"
                    cost, t = None, value
            else:
                if pending is None:
                    for hint in hints.comparison(pc, x, y):
                        facts.append((None, hint))
                        if math is not None:
                            math.facts.append((None, hint))
                sym = {0x10:"<", 0x11:">", 0x14:"="}[op]
                t = f"flag ({x} {sym} {y})"
            stack.insert(0, f"({t})")
        elif op == 0x19:
            x = stack[0]
            stack[0] = str(2**256-1-int(x)) if x.isdigit() else f"(modulus-1-{x})"
        elif op == 0x15:
            stack[0] = f"(flag ({stack[0]} = 0))"
        elif op == 0x17:
            newer, older = stack[:2]
            stack[:2] = [f"({newer} ||| {older})"]
            if joined is not None:
                yield f"  have {hyp} := {step(image, pc, path, 3, nxt, stack)}"
                yield f"  rw [{joined}, Nat.or_zero] at {hyp}"
                stack[0] = newer
                cost, joined = None, None
        elif op == 0x57 and capacity:
            x, n, k, bound = capacity
            if stack[0] != str(image.reject):
                raise ValueError("capacity check must use the empty rejection edge")
            yield (f"  rcases capacityBranch (x := {x}) (n := {n}) (k := {k}) {path} "
                   f"{bound} (by decide) (by rfl) jump (by simp) with ⟨g{pc},{hyp}⟩ | ⟨g{pc},q⟩")
            yield "  case inr =>"
            yield "    have failed := q.abort dispatch.reject (by simp) (Nat.le_refl _)"
            small = f"{x}+{n} < {1<<k}"
            yield from finish(j, m, image, proofs, facts + [(f"g{pc}", "¬ " + small)],
                              hints, "empty", "s", None, "    ")
            facts.append((f"g{pc}", small))
            stack[:3] = [f"({x}+{n})"]
            for hint in hints.add(pc, 1, x, n, stack[0]):
                facts.append((None, hint))
            capacity = math = cost = None
        elif op == 0x57:
            dest, condition = stack[:2]
            del stack[:2]
            if pending is not None:
                if dest != str(image.reject):
                    raise ValueError("merged checks must share the empty rejection edge")
                yield f"  rcases branch {path} (by rfl) jump (by simp) with ⟨zero,_⟩ | ⟨_,q⟩"
                yield f"  · exact ({pending} (Nat.or_eq_zero_iff.mp zero).2).elim"
                yield "  have failed := q.abort dispatch.reject (by simp) (Nat.le_refl _)"
                yield from finish(j, m, image, proofs, facts, hints, "empty", "s", None, "  ")
                return
            destination = "jump"
            if dest != str(image.reject):
                destination = image.replay.destination(proofs, code, closed) if image.replay else f"(by {closed})"
            # A positive guard can fall through to a typed encoder and
            # jump directly to the common continuation on success.
            inverse = (split is None and code.startswith(b"\x5b\x63", nxt)
                       and code.startswith(b"\x59\x52", nxt+6))
            if inverse:
                if not dest.isdigit() or not nxt < int(dest) < len(code) or code[int(dest)] != 0x5b:
                    raise ValueError("expected a forward jump past a typed failure")
                yield f"  rcases branch {path} (by rfl) {destination} (by simp) with ⟨g{pc},q⟩ | ⟨g{pc},{hyp}⟩"
                yield "  case inl =>"
                facts.append((f"g{pc}", condition + " = 0"))
                dest, nxt = str(nxt), int(dest)
            else:
                yield f"  rcases branch {path} (by rfl) {destination} (by simp) with ⟨g{pc},{hyp}⟩ | ⟨g{pc},q⟩"
                yield "  case inr =>"
                facts.append((f"g{pc}", condition + " ≠ 0"))
            # An implicit debit may precede all address comparisons. The
            # rollback block can sit before or after the method depending
            # on dispatch. Its instructions are replayed below in either case.
            barrier = (dest.isdigit() and
                       code[int(dest):int(dest)+8] == bytes.fromhex("5b5f5fa05b5f5ffd"))
            if split is not None and not barrier:
                if not dest.isdigit() or not nxt < int(dest) < len(code) or code[int(dest)] != 0x5b:
                    raise ValueError("expected a forward conditional jump to JUMPDEST")
                at = int(dest) + 1
                yield f"    have d{pc} := {step(image, at-1, 'q', 1, at, stack)}"
                side = list(split(True, facts[:], at, stack[:], st, f"d{pc}"))
                for part in side:
                    line = part.emit(proofs) if isinstance(part, Arithmetic) else part
                    yield "\n".join("  "+s for s in line.splitlines())
                facts[-1] = (f"g{pc}", condition + " = 0")
                yield from split(False, facts, nxt, stack, st, hyp)
                return
            # Empty branches, including inferred checks before a require,
            # have no error payload. Only a relocated handler consumes one.
            why = next(reasons, None) if reasons is not None and dest != str(image.reject) else None
            if why is not None:
                at = int(dest)+1
                yield f"    have d0 := {step(image, at-1, 'q', 1, at, stack)}"
                # Build this side path independently, so that neither its
                # bounds nor any newly touched slot reach a successful call.
                side = list(walk(j, m, image, proofs, deepcopy(hints), facts[:], at,
                                 stack[:], st, "d0", failure=why, via=pc))
                for part in side:
                    line = part.emit(proofs) if isinstance(part, Arithmetic) else part
                    yield "\n".join("  "+s for s in line.splitlines())
            elif dest == str(image.reject):
                yield "    have failed := q.abort dispatch.reject (by simp) (Nat.le_refl _)"
            else:
                k = int(dest)
                yield f"    have d0 := {step(image, k, 'q', 1, k+1, stack)}"
                log = code[k:k+4] == b"\x5b\x5f\x5f\xa0"
                legacy = code[k:k+4] == b"\x5b\x5f\x5f\x55"
                if log or legacy:
                    yield f"""    have d1 := {step(image, k+1, 'd0', 2, k+2, ['0']+stack)}
    have d2 := {step(image, k+2, 'd1', 2, k+3, ['0','0']+stack)}"""
                else:
                    if code[k+1] == 0x5f:
                        slot, price, offset = 0, 2, k+2
                    elif code[k+1] == 0x60:
                        slot, price, offset = code[k+2], 3, k+3
                    else:
                        raise ValueError("expected a static write probe")
                    yield f"    have d2 := {step(image, k+1, 'd0', price, offset, [slot]+stack)}"
                static_fail = "staticLog d2" if log else "d2.staticWrite"
                yield f"""    by_cases hs : e.static = true
    · have failed := {static_fail} (by rfl) hs"""
                yield from finish(j, m, image, proofs, facts, hints, "static", "s", None, "      ")
                yield "    have writable : e.static = false := by simpa using hs"
                if legacy:
                    yield f"""    have d3 := d2.store (by rfl) writable (by simp)
    have failed := d3.abort (by {closed}) (by simp) (Nat.le_refl _)"""
                elif log:
                    yield f"    have failed := logFailure d2 (by rfl) writable (by {closed}) (by simp)"
                else:
                    yield f"    have failed := warmFailure d2 (by rfl) writable rfl (by rfl) (by {closed}) (by simp)"
            if why is None:
                yield from finish(j, m, image, proofs, facts, hints, "empty", "s", None, "    ", dest != str(image.reject))
            facts[-1] = (f"g{pc}", condition + (" ≠ 0" if inverse else " = 0"))
            math = None
            cost = None
        elif op == 0:
            yield f"  have paid := {path}.halt (rev := false) (data := []) (by rfl) (Nat.le_refl _)"
            yield from finish(j, m, image, proofs, facts, hints, "write" if static else "view", st, "0", "  ")
            return
        elif op == 0x52:
            rule = "answerSized" if code[pc+1:pc+2] == b"\x59" else "answer"
            yield f"  have paid := {rule} {previous} (by {closed}) (by simp)"
            yield from finish(j, m, image, proofs, facts, hints, "write" if static else "view", st, stack[1], "  ")
            return
        else:
            raise ValueError(f"unsupported instruction {op} at {pc}")
        # A closed read equality avoids unfolding byte * 256^(n-1) in
        # an open step, which can exhaust defeq recursion even for PUSH3.
        if 0x62 <= op <= 0x7f:
            raw = f"(read {op-0x5f} (code.drop {pc+1}))"
            yield f"  have {hyp} := {step(image, pc, path, 3, nxt, [raw]+stack[1:])}"
            yield f"  rw [show {raw} = {stack[0]} by {closed}] at {hyp}"
        elif cost:
            yield f"  have {hyp} := {step(image, pc, path, cost, nxt, stack)}"
        previous, path, pc = path, hyp, nxt
        raw_guard = op in (6, 0x16) or shifted == "tickRight"
        if (pending is None and failure is None and joined is None
                and (raw_guard or op in (0x10, 0x11, 0x14, 0x15))
                and starts_pair(code, pc, modulo=raw_guard)):
            # If guard one fails we still execute guard two. Its intermediate
            # arithmetic may wrap, so replay raw words until OR forces REVERT.
            # Only use guard one's bound on the complementary path.
            joined = f"guard{pc}"
            yield f"  by_cases {joined} : {stack[0]} = 0"
            yield "  case neg =>"
            side = walk(j, m, image, proofs, deepcopy(hints),
                        facts + [(joined, stack[0] + " ≠ 0")], pc, stack[:], st, path, pending=joined)
            for line in side:
                yield "\n".join("  "+x for x in line.splitlines())
            facts.append((joined, stack[0] + " = 0"))
            math = None



def emit_logs(j, m, image, proofs, hints, facts, stack, st, path, writable, pc):
    """Reconstruct ABI order from the actual symbolic stack. Lean checks each
    payload, signature, offset and topic group against the declared event."""
    closed = hints.tactics.closed
    offset, entries, before_logs = 0, [], st
    for k, decl in enumerate(hints.events):
        mask = decl["indexed"]
        words = len(mask) - sum(mask)
        args = stack[:len(mask)]
        del stack[:len(mask)]
        if len(args) < len(mask):
            raise ValueError("event stack underflow")
        pools = iter(args[:words]), iter(args[words:])
        item = "⟨" + event(decl) + ", " + seq(next(pools[i]) for i in mask) + "⟩"
        record = "recordCosted" if image.fees else "record"
        yield (f"  have log{k} := Auto.{record} (pc := {pc}) (off := {offset}) {item} {seq(stack)} {path} "
               f"(by change eventBlock code {pc} {offset} (eventTag {event(decl)}) "
               f"{words} {sum(mask)} = true; {closed}) "
               "(by simp only [List.length_nil, List.length_append, sizeWords] <;> rfl) (by decide) (by simp [fields]) (by simp [fields])")
        if not writable:
            yield "  by_cases hs : e.static = true"
            yield f"  · have failed := log{k}.1 hs"
            yield from finish(j, m, image, proofs, facts, hints, "static", "s", None, "    ")
            yield "  have writable : e.static = false := by simpa using hs"
            writable = True
        path = f"logged{k}"
        bind = f"have {path}" if image.fees else f"obtain ⟨_,{path}⟩"
        yield f"  {bind} := log{k}.2 writable"
        st = f"(logOne {st} e {item})"
        entries.append(item)
        pc += 36 + 2*words + ((32*words).bit_length()+7) // 8 + (offset.bit_length()+7) // 8
        offset += 32*words
    if m["output"] == "unit":
        yield f"  have paid := {path}.halt (rev := false) (data := []) (by rfl) (Nat.le_refl _)"
        value = "0"
    else:
        answer = "have paid := Auto.answerLoggedCosted" if image.fees else "obtain ⟨_,paid⟩ := Auto.answerLogged"
        yield (f"  {answer} (pc := {pc}) (off := {offset}) {path} "
               f"(by {closed}) (by simp only [List.length_nil, List.length_append, sizeWords] <;> rfl) (by decide) (by simp)")
        value = stack[0]
    yield from finish(j, m, image, proofs, facts, hints, "write", st, value, "  ", entries=entries, before_logs=before_logs)


def local_divisions(m, hints):
    """Reconcile local solution syntax with each path's executed stack.

    A failing debit can precede the division, so recover the divisor from
    the source and ask Lean whether the earlier guards already imply d ≠ 0.
    Orient only an actually reversed ceiling bias. Global add_comm rewrites
    unrelated addresses and loses the connection to the balance bounds.
    """
    terms = {term: word for word, term in hints.terms.items()}
    seen = set()
    for i, (op, _, t) in enumerate(rules(m["body"])):
        if op != "check" or t[0] != "div":
            continue
        _, n, d = t
        if d not in terms:
            continue
        if d not in seen:
            yield f"try have localNonzero{i} : {terms[d]} ≠ 0 := by omega"
            seen.add(d)
        if n[0] == "sub" and n[2] == ("lit", 1) and n[1][0] == "add" and n[1][2] == d:
            base = n[1][1]
            if base in terms and ("add", d, base) in terms:
                # Keep definitional equalities such as the modulus bound in
                # the context. Even simp only can discard them as trivial.
                yield f"try rw [Nat.add_comm {terms[d]} {terms[base]}] at *"


def finish(j, m, image, proofs, facts, hints, kind, st, value, indent, guarded=False, *, entries=(), before_logs=None):
    prefix = getattr(hints, "prefix", None)
    if prefix and prefix.grant and kind == "view":
        kind = "write"
        yield indent + "have writable := yes"
        yield indent + "have hs : ¬ e.static = true := by simp [yes]"
    closed = hints.tactics.closed
    error = {"static": ".failure .staticViolation", "empty": ".failure .empty"}
    if kind == "typed":
        why, words = value
        error["typed"] = f".failure (.typed {quote(why.name)} {seq(words)})"
    result = error.get(kind, f".success {value}")
    receipt = {"typed": "failed", "static": "⟨hs,rfl,failed⟩", "empty": "⟨rfl,_,failed⟩",
               "write": "⟨rfl,fun h => (hs h).elim,_,paid⟩",
               "view": "⟨rfl,fun _ => rfl,_,paid⟩"}[kind]
    logs = " " + seq(entries) if entries else ""
    decls = " spec.errors" + logs if hints.errors or entries else ""
    success = kind in ("view", "write")
    if prefix and prefix.grant and kind == "static":
        yield indent + "simp [yes] at hs"
        return
    start = "origin" if prefix else "s"
    final = start if prefix and not success else st
    if success and prefix and prefix.access:
        commit = "commitLogs,logOne" if entries else "commitLogs"
        logs_ok = (f"by simp only [{commit},Storage.State.store,Storage.State.touch,"
                   "List.foldl_cons,List.foldl_nil,logs]")
        receipt = receipt.replace("⟨rfl,", "⟨" + logs_ok + ",")
    yield indent + f"have receipt : Settles code i e {start} m{j} ({result}) {final}{decls} := {receipt}"
    if image.fees:
        path = {"typed": "priced", "empty": "failed"}.get(kind, "paid")
        # Payload costs depend on arity alone. Erase the values of the
        # arguments, which can include free state and calldata variables.
        check = "simp [fields] <;> decide +kernel" if entries or kind == "typed" else "decide +kernel"
        price = ".inl ⟨hs,failed⟩" if kind == "static" else f".done {path} (by {check})"
        if prefix:
            yield indent + f"refine ⟨fun _ => ?_, {price}⟩"
        else:
            yield indent + f"refine namedPaid dispatch.valid (dispatch.names .k{j}) env good ?_ ({price})"
    lemma = f"obligation{j}_{len(proofs)}"
    args, actuals, formals = binders(lemma, m, proofs, facts)
    static = kind == "static"
    actuals.append("env.1")
    formals.append("(callerBound : e.caller < 2^160)")
    if static or kind == "write" or guarded:
        actuals.append("hs" if static else "writable")
        formals.append(f"(hs : e.static = {str(static).lower()})")
    before, after = "state layout s", f"state layout {st}"
    if prefix:
        before, after = prefix.projections(formals, actuals, success, after)
    proofs.append("    " + " ".join(formals) + " :")
    proofs.append(f"    {before_logs or st}.Valid ∧ Meets m{j}")
    proofs.append(f"      {{args := {seq(args)}, sender := e.caller, read := {before}, static := e.static}}")
    proofs.append(f"      spec ({before}) ({after}) ({result}){logs} := by")
    hypotheses(image, facts, proofs, m)
    if image.totals and kind in ("view", "write"):
        extra = ", logOne" if hints.events else ""
        identity = all(word == f"(s.current {slot})" for slot, word in hints.stored.items())
        fields = {} if identity else hints.field_owners
        proofs.extend(auto_totals.preserve(image, st, hints.owners, extra,
                                            field_owners=fields, readonly=not hints.stored))
    if prefix and prefix.access:
        proofs.append(f"  let charged := DSL.Key.relation relationName {prefix.keys}")
    # Apply an address alias to all slot reads in both the goal and the
    # guard hypotheses, before unfolding the transition relation.
    if image.banks:
        refs = {v for name, pred in facts if name and (cmp := owner_comparison(pred))
                for v in cmp.groups()}
        for n, ty in enumerate(m["inputs"]):
            if ty == "address" and argument(n) in refs:
                proofs.append(f"  try subst {argument(n)}")
    for n, ty in enumerate(m["inputs"]):
        if ty == "bool" and any(pred.startswith((f"(flag (param{n} = 0)", f"param{n} "))
                                for name, pred in facts if name is not None):
            proofs.append(f"  try have bit{n} : param{n} = 1 := by omega")
    pad = "  "
    if any(name is None for name, _ in facts):
        proofs.extend(["  first", "  | (exfalso; omega)", "  |"])
        pad = "    "
    if hints.local:
        proofs.extend(pad + tactic for tactic in local_divisions(m, hints))
    proofs.append(pad + "constructor")
    store = ("· repeat' first | exact good.1 | assumption | refine Storage.State.Valid.store ?_ _ _ ?_ "
             "| refine touchValid ?_ | omega | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)")
    if hints.tactics.solver:
        store += f" | {hints.tactics.solver}"
    proofs.append(pad + store)
    if kind == "view" and hints.quotients:
        hints.returned = hints.lookup(value)
    if kind == "write":
        hints.decoded(image)
    biases = set(coefficients(m, additive=True))
    factors = sorted(set(coefficients(m)) | biases)
    # Even a leading partial expression (e.g. a division in the first let)
    # can delay Frame.close until its guard is proved. Expose the debit
    # equations before splitting the resulting conjunction.
    clauses = [r["clause"] for r in m["body"]]
    debits = kind == "write" and any(
        "debit" in c.get("write", {}).get("effect", {}) for c in clauses)
    deferred = debits and any("check" in c for c in clauses)
    # The router may check x != 0 for the source condition 0 < x.
    # Proving that condition can expose a debit only on the second pass.
    if (debits and not deferred and not image.banks and getattr(image, "positive_debits", False)
            and any("require" in c and expr(c["require"]["condition"])[:2] == ("lt", ("lit", 0))
                    for c in clauses)):
        proofs.append(pad + POSITIVE_DEBIT)
        deferred = True
    proofs.extend(discharge(j, kind, pad, hints, image.slots.values(), factors, sorted(biases), deferred))
    params = " ".join(argument(n) for n in range(len(args)))
    proof = f"({lemma} s e {params} good {' '.join(actuals)})"
    if prefix:
        yield from prefix.combine(j, success, proof, indent)
        if not success:
            return
    else:
        yield indent + f"refine combine good receipt inputs {proof} ?_"
    for _ in entries:
        yield indent + "apply Preserves.log"
    if image.banks and kind == "write":
        yield indent + "have callerBound := env.1"
        yield indent + "repeat' first | exact Preserves.refl | apply Preserves.touch | apply Preserves.storeAt"
        yield indent + "all_goals simp [Allocated, occupied, banks, layout, List.filterMap] <;> omega"
    elif entries:
        # Peel interleaved SLOADs before the stores they follow. Reads
        # before the first store are definitionally covered by refl.
        for tail in reversed(before_logs.split(".store ")[1:]):
            for _ in range(tail.count(".touch ")):
                yield indent + "apply Preserves.touch"
            yield indent + "apply Preserves.store"
            yield indent + f"· {closed}"
        yield indent + "exact Preserves.refl"
    else:
        yield indent + f"repeat' first | exact Preserves.refl | apply Preserves.touch | apply Preserves.store <;> try {closed}"


def fixed_terms(node):
    """Literal leaves of a closed arithmetic term, or None if it reads input."""
    if not isinstance(node, dict):
        return
    if "lit" in node:
        return [node["lit"]["n"]]
    for op in ("add", "sub", "mul", "div"):
        if op in node:
            a, b = (fixed_terms(node[op][key]) for key in ("x", "y"))
            if a is not None and b is not None:
                return a + b


def coefficients(node, *, additive=False):
    """Large right-hand factors and additive biases in the source AST."""
    if isinstance(node, list):
        for item in node:
            yield from coefficients(item, additive=additive)
    elif isinstance(node, dict):
        if not additive and "mul" in node and "lit" in node["mul"]["y"]:
            n = node["mul"]["y"]["lit"]["n"]
            if wide_coefficient(n):
                yield n
        if additive and "add" in node and "mul" in node["add"]["x"]:
            # Nat.add can unfold a huge right operand during symbolic
            # evaluation, even if that operand is written as (scale - 1).
            for n in fixed_terms(node["add"]["y"]) or ():
                if wide_coefficient(n):
                    yield n
        for item in node.values():
            yield from coefficients(item, additive=additive)


def field_equations(image, indent, pure="", *, initial=False, owners=(), field_owners=None, prefix=None):
    """Eliminate the universal key by declaration, leaving its owner arbitrary."""
    extra = (", empty, Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, "
             "slot, Deployment.initial" if initial else "")
    yield indent + "all_goals intro key"
    yield indent + "all_goals cases key with"
    for variant in ("scalar name", "field name owner", "relation name a b"):
        yield indent + f"| {variant} =>"
        if not variant.startswith("relation"):
            names = (list(image.banks) if variant.startswith("field") else
                     [*image.slots, *image.derived, *(p.high for p in image.packing), *image.banks])
            # Split only on the owners of this field. Substitution closes
            # the matching branch, so N writes produce N+1 cases.
            indexed = variant.startswith("field") and field_owners is not None
            if indexed:
                yield indent + "  all_goals by_cases inRange : owner < 2^160"
            for i, name in enumerate(names):
                matched = "subst name"
                if indexed and name in field_owners:
                    targets = field_owners[name]
                    if isinstance(targets, str):
                        targets = [targets]
                    cases = "skip"
                    for j, target in reversed(list(enumerate(targets))):
                        h = f"owner{i}_{j}"
                        cases = (f"(by_cases {h} : owner = {target} <;> "
                                 f"first | (have rev{h} := Ne.symm {h}; {cases}) | subst owner)")
                    matched = f"(subst name; {cases})"
                yield indent + f"  all_goals try by_cases name{i} : name = {quote(name)}"
                yield indent + f"  all_goals first | (have revName{i} := Ne.symm name{i}; have notKey{i} := beq_false_of_ne name{i}) | {matched} | skip"
            if variant.startswith("field") and not indexed and (not initial or owners):
                yield indent + "  all_goals by_cases inRange : owner < 2^160"
                for i, owner in enumerate(owners):
                    yield indent + f"  all_goals try by_cases owner{i} : owner = {owner}"
                    yield indent + f"  all_goals first | have revOwner{i} := Ne.symm owner{i} | subst owner | skip"
        if variant.startswith("relation") and prefix and prefix.access:
            yield from prefix.equations(indent + "  ")
        # Keep large bank offsets on the left. Kernel reduction of owner + 2^160
        # can otherwise unfold Nat.add recursively while comparing two stores.
        tactic = "try simp" if prefix and prefix.access else "simp"
        yield indent + (f"  all_goals {tactic} [-Nat.reduceEqDiff, layout, state, List.lookup, banks, List.filterMap, Update.target, "
                        "equation, Equation.holds, Storage.State.store, Storage.State.touch, "
                        f"Nat.mod_add_div, bne_iff_ne, beq_iff_eq{pure}{extra}, *]")
        yield indent + "  all_goals try simp [-Nat.reduceEqDiff, *]"
        yield indent + "  all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
        if image.totals and variant.startswith("field") and not initial:
            # An inferred base sharing a credit must witness the balance
            # before that credit. Its value can be zero on a self-transfer.
            yield indent + "  all_goals try (apply inferredBase; omega)"
            yield indent + "  all_goals try (apply Nat.exists_eq_add_of_le'; omega)"
        yield indent + "  all_goals try omega"


def individual(image, owners):
    """Prove the postcondition at an arbitrary address, including untouched owners."""
    yield "    intro owner within"
    facts = []
    for i, test in enumerate(image.individual):
        fact = f"before{i}"
        facts.append(fact)
        yield f"    have {fact} := good.2.2 {test} (by simp [spec]) owner within"
    for j, target in enumerate(owners):
        # On an alias branch finish() may already have substituted this
        # address argument. The split is optional, the goal still must close.
        attempt = "" if target == "e.caller" else "try "
        yield f"    all_goals {attempt}by_cases same{j} : owner = {target}"
    yield f"    all_goals simp [{ENTITY_SIMP}, *] at {' '.join(facts)} ⊢"
    yield "    all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
    yield "    all_goals omega"


def discharge(j, kind, indent, hints, slots, factors, biases, deferred):
    if factors:
        # Keep large constants opaque while checking Method.execute. Using
        # an equality rather than a fresh assumption binds the exact literal.
        yield indent + f"unfold m{j}"
        yield indent + "rw [" + ", ".join(f"← coefficient_eq {n}" for n in factors) + "]"
    wire = "wireArgs, logOne, " if hints.events else ("wireArgs, " if hints.errors else "")
    if hints.constrained:
        wire += "List.mapM_cons, List.mapM_nil, "
    if kind == "empty" and hints.quotient_guard:
        wire += "↓FullMath.undefinedDiv, "
    # Keep the goal and the DIV bounds in polynomial() on the same quotient.
    # Once omega proves 0 < d, simp would rewrite (d + x) / d to x / d + 1
    # only in the goal. The generalized quotient would then miss that product.
    keep_div = ""
    if kind == "write" and hints.inferred:
        for n, d in hints.quotients.values():
            term = hints.lookup(n)
            if not d.isdigit() and term[0] == "add" and hints.lookup(d) in term[1:]:
                keep_div = "-Nat.add_div_left, -Nat.add_div_right, "
                break
    if hints.image.banks:
        wire += "banks, List.filterMap, "
    invariants = ("invariantClear" if hints.image.replay and hints.image.replay.trivial
                  else "spec, Contract.invariant, Invariant.holdsAt")
    prefix = getattr(hints, "prefix", None)
    if prefix and prefix.debit:
        wire = "modulus, relationName, " + wire
        yield from prefix.funding(indent)
    step = f"""[-Nat.add_eq_zero_iff, {keep_div}{wire}Meets, m{j}, Method.execute, Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply,
{indent}  DSL.Frame.fail, enabled, Change.update, Expr.key, Expr.eval, Failure.fromNotice, DSL.Frame.close,
{indent}  underfunded, Equation.underfunded, equation, Update.target, Method.outputValue, Expr.output,
{indent}  List.foldlM, List.zip, List.lookup, state, layout, bind, Option.bind, pure,
{indent}  Plan.realizes, Good, {invariants}, Storage.State.store,
{indent}  Storage.State.touch, *]"""
    yield indent + ("all_goals simp " if prefix and prefix.debit else "simp ") + step
    if hints.operator_branches:
        # Substituting an address can hide an earlier disequality. Resolve
        # it from all hypotheses, then continue the interpreter. The same
        # step separates scalar slots from the address-indexed field banks.
        yield indent + "all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
        yield indent + "all_goals try simp " + step
    if factors:
        # Keep the right operand symbolic in sums until it has been
        # commuted. Apply one orientation per pass to avoid rewrite cycles.
        for n in biases:
            yield indent + f"all_goals try simp only [fun a => Nat.add_comm a (coefficient {n}).1]"
        yield indent + "all_goals try simp only [coefficient_eq]"
        if hints.local:
            yield indent + "all_goals try simp [-Nat.add_eq_zero_iff, *]"
    elif hints.local:
        # local_divisions already aligned the ceiling bias. Commuting sums
        # in just the goal can detach a limit check from its stack quotient.
        yield indent + f"all_goals try simp (disch := omega) [{keep_div}inv, leYes, leNo, ltYes, ltNo]"
    yield indent + f"all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, {keep_div}leYes, leNo, ltYes, ltNo]"
    if deferred or hints.image.banks:
        yield indent + f"all_goals try simp (disch := omega) [{keep_div}equation, Update.target, ltYes, ltNo]"
    if hints.image.totals and kind in ("view", "write"):
        # First expose the postcondition. Ask omega about storage keys
        # only at the resulting lookups, not during every simp reduction.
        yield indent + "all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]"
    if kind in ("empty", "typed", "static"):
        # An exit can be dead by the entry invariant and the path alone.
        yield indent + "all_goals try (exfalso; omega)"
        # d = 0 can reduce k <= d to k = 0 in a preceding guard,
        # including when a static write fails before division.
        if hints.bound_pair:
            yield indent + "all_goals try simp (disch := omega) [ite_eq_left, ite_eq_right]"
    if kind in ("empty", "typed"):
        for n, pred in enumerate(hints.cases):
            yield indent + f"all_goals by_cases gcase{n} : {pred} <;> try simp [gcase{n}]"
            if hints.image.banks and " = " in pred:
                yield indent + f"all_goals try have revCase{n} := Ne.symm gcase{n}"
        if hints.cases and hints.image.banks:
            yield indent + "all_goals try simp (disch := omega) [ltYes, ltNo, *]"
            yield indent + "all_goals try (intros; exfalso; omega)"
    if hints.errors or hints.events:
        yield indent + "all_goals try simp [equation, Update.target, List.lookup, wireArgs, Ty.fits, Expr.output, Expr.eval, state, bind, Option.bind, pure, *]"
        yield indent + f"all_goals try simp (disch := omega) [-Nat.add_eq_zero_iff, {keep_div}leYes, leNo, ltYes, ltNo]"
    if kind == "typed" and hints.quotients:
        # A typed payload can carry a sum of partial quotients.
        yield indent + "all_goals try omega"
    if kind in ("view", "write"):
        # Commuted stack operands can sit underneath a floor. Normalize
        # structurally before solving linear goals. Generalizing such floors
        # loses their exact relationship to the source and forces expensive
        # definitional equality checks on unrelated terms with large literals.
        floors = hints.linear_division()

        def solve():
            if not floors and (hints.quotients or hints.products):
                if any(str(k).startswith("Decoded") for k in hints.quotients) and hints.packed:
                    # simp may eliminate a multiple of the radix from the
                    # low numerator. Match the floor in the resulting goal.
                    yield indent + "  | exact Nat.mul_div_le _ _"
                    yield indent + "  | exact Nat.div_mul_le_self _ _"
                    yield indent + "  | exact Nat.lt_mul_div_succ _ (by omega)"
                    yield indent + "  | (rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (by omega))"
                yield indent + "  | omega"
                yield indent + "  |"
                for line in hints.polynomial(slots):
                    yield indent + "    " + line
                # A failed polynomial proof restores the original expression.
                # No need to send it to the solver both before and after the attempt.
                yield indent + "  | " + (hints.tactics.solver or "omega")
            else:
                yield indent + "  | " + hints.tactics.arithmetic

        normalize = "all_goals try simp only [Nat.add_comm]"
        if floors:
            yield indent + normalize
        elif kind == "view" and hints.quotients:
            # Normalize a commuted denominator before discharging the
            # output word bound via the DIV operand's Nat.div_le_self.
            # Normalize the nonzero and range witnesses along with the
            # expression. A partial division introduces its own failure
            # branch before the check that the return value fits the ABI.
            yield indent + normalize + " at *"
            yield indent + "all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left, ltYes, ltNo]"
        # Normalization may commute an addition inside a derived location,
        # including an unpacked denominator. Infer the normalized read
        # layout from the goal. The outer theorem still pins the original.
        computed = hints.image.packing or hints.image.derived
        layout = "" if kind == "view" and hints.quotients and computed else " (l := layout)"
        yield indent + "all_goals repeat' apply And.intro"
        yield indent + "all_goals"
        yield indent + "  first"
        if hints.image.banks:
            if hints.image.totals:
                yield indent + "  | assumption"
            yield indent + "  | unfold DSL.Equations"
            if hints.image.individual:
                yield indent + "  |"
                yield from (indent + line for line in individual(hints.image, hints.owners))
        else:
            yield indent + f"  | apply namedEquations{layout} rfl"
        # A positive guard can expose a delayed underfunded equation in
        # Frame.close only after ltYes/ltNo discharged the previous guard.
        # Reducing that equation may also expose the returned quotient
        # with operands reversed by the stack scheduler.
        commute = ", Nat.add_comm" if kind == "write" and hints.quotients else ""
        yield indent + f"  | (simp [equation, Update.target{commute}]; done)"
        yield from solve()
        pure = ", Expr.eval, bind, Option.bind, pure, -Prod.forall, List.forall_mem_cons" if hints.constrained else ""
        if hints.image.wide:
            pure += ", Nat.mod_add_div, word"
        if hints.image.banks:
            yield from field_equations(hints.image, indent, pure, owners=hints.owners, prefix=prefix)
        else:
            yield indent + f"all_goals first | exact absentState{layout} rfl | simp [layout, state, List.lookup, Update.target, equation, Equation.holds, Storage.State.store, Storage.State.touch{pure}]"
        if floors:
            yield indent + normalize
        # Constraints become arithmetic goals only after namedEquations
        # projects the final value of each field, including inferred fields.
        if hints.constrained:
            yield indent + "all_goals repeat' apply And.intro"
            # Keep the proven rounding band, but prevent omega from unfolding
            # the division and its rounding bit on a mismatched implementation.
            for pc, (q, _) in hints.rounded_terms.items():
                yield indent + f"all_goals generalize {q} = rounded{pc} at *"
            # A common scale in the goal and the band can stay abstract.
            # This also stops omega from eliminating huge coefficients when
            # the actual PUSH and the scale in the spec disagree.
            for d, pc in {d: pc for pc, (_, d) in hints.rounded_terms.items()}.items():
                if d.isdigit() and wide_coefficient(d):
                    yield indent + f"all_goals generalize {d} = denominator{pc} at *"
            # For scaled inequalities, keep the divisor symbolic in the
            # products while retaining its value as a linear hypothesis.
            # Eliminating DIV by a large literal directly can exhaust omega.
            scales = {}
            for pc, (x, d) in hints.quotients.items():
                if d.isdigit() and wide_coefficient(d):
                    scales[d] = pc
                    yield indent + f"all_goals have floor{pc} := Nat.div_mul_le_self {x} {d}"
                    yield indent + f"all_goals have ceil{pc} := Nat.lt_mul_div_succ {x} (b := {d}) (by decide)"
                    yield indent + f"all_goals rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm {d}] at ceil{pc}"
                    yield indent + f"all_goals try simp at floor{pc} ceil{pc}"
            for d, pc in scales.items():
                yield indent + f"all_goals generalize scale{pc} : {d} = unit{pc} at *"
            yield indent + "all_goals"
            yield indent + "  first"
            yield from solve()
        else:
            yield indent + "all_goals " + hints.tactics.arithmetic


def constructor_update(key, value):
    if isinstance(key, tuple):
        return f".assign (.field {quote(key[1])} sender) {value}"
    return f".assign (.scalar {quote(key)}) {value if value is not None else 'sender'}"


def generate(raw, data, image, init=None, *, trust=None, fees=None, creation_limit=None,
             leaves=True, instructions=True, positive_debits=True):
    tactics = Tactics(trust)
    closed = tactics.closed
    if fees is not None:
        if not fees or len(fees) != len(data["ast"]["contract"]["methods"]):
            raise ValueError("expected a gas limit for each ABI entry")
        image = replace(image, fees=tuple(fees))
        yield "import Hence.IR.Auto.FrameGas"
    if creation_limit is not None:
        if init is None or not image.fees or type(creation_limit) is not int or not 0 <= creation_limit < 2**64:
            raise ValueError("expected checked constructor and method limits")
        if "constructor" in data:
            yield "import Hence.IR.Auto.ConstructorGas"
            subject = f"ConstructorGas creation code {len(data['constructor']['inputs'])}"
        else:
            yield "import Hence.IR.Auto.CreationGas"
            subject = "CreationGas creation code"
    if tactics.solver:
        yield "import Hence.Automation.Solver"
    contract = data["ast"]["contract"]
    image = replace(image)
    image.positive_debits = positive_debits
    enabled = instructions and leaves and any(m["body"] for m in contract["methods"])
    image.replay = auto_instruction.Replay(contract) if enabled else None
    image.totals = tuple(i["sum"] for i in contract["invariants"] if "sum" in i)
    image.individual = tuple(f'(.every {term(expr(i["every"]["predicate"]))})'
                             for i in contract["invariants"] if "every" in i)
    if image.totals:
        yield "import Hence.DSL.Conservation"
    yield "import Hence.DSL.Property.Unique"
    yield from header(raw, data, image, closed, leaves=leaves)
    yield from auto_unique.certificate(contract, data.get("constructor"), tactics)
    yield from storage_map(image)
    yield from auto_extension.certificate(data, image, closed)
    if image.fees:
        entries = seq(f"({quote(m['name'])}, {limit})" for m, limit in
                      zip(data["ast"]["contract"]["methods"], image.fees))
        yield f"def fees : Fees := {entries}"
    if image.totals:
        yield auto_totals.PAIR
    for j, m in enumerate(data["ast"]["contract"]["methods"]):
        proofs = []
        parts = list(execution(j, m, image, proofs, data["ast"]["contract"], data.get("errorTags", []),
                               tactics, source=raw, leaves=leaves))
        body = [part.emit(proofs) if isinstance(part, Arithmetic) else part for part in parts]
        yield from proofs
        yield from body
    if image.fees:
        yield "\ntheorem metered : Auto.Routed spec layout code (Costed spec layout code fees) := by"
        yield "  apply dispatch.routePost"
    else:
        yield "\ntheorem runtime : Runtime spec layout code := by"
        yield "  apply dispatch.runtime"
    yield "  · intro k\n    cases k"
    for j in range(len(image.entries)):
        yield f"    · exact arm{j}"
    yield "  · intro k\n    cases k"
    for j, m in enumerate(data["ast"]["contract"]["methods"]):
        keep = image.mode == "compact" or (image.mode in ("fused", "local", "grouped") and j != image.terminal)
        opts = f"(keep := {str(keep).lower()})"
        if image.preload:
            yield f"    · {closed}"
        elif checks(m) or tuple_args(m):
            yield f"    · exact screen{j}.dirty {opts}"
        else:
            yield f"    · exact uintClean (pc := {image.starts[j]}) {opts} m{j} (by {closed})"
    if image.fees:
        yield "\ntheorem runtime : Runtime spec layout code := metered.runtime"
    yield ""
    if init is not None and "constructor" in data:
        yield from auto_parameter.certificate(data, image, init, closed=closed)
    elif init is not None:
        d = data["ast"]["contract"]
        pairs = initial(d)
        plan = initial_plan(d, image.slots, image.packing, image.banks)
        fixed = seq(f"({quote(k)}, {v})" for k, v in plan["initial"])
        callers = seq(map(quote, plan["callers"]))
        endowed = seq(plan["endowed"])
        updates = seq(constructor_update(k, v) for k, v in pairs)
        owners = ["sender"] if any(isinstance(k, tuple) for k, _ in pairs) else []
        addresses = "".join(
            f"  have bank{tag} : Genesis.Endow.key sender {tag} = {tag << 160} + sender := "
            f"Genesis.Endow.address valid (by {closed})\n"
            for tag, _ in plan["endowed"])
        if image.totals:
            extra = (", Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp,"
                     " Proof.Inventory.Boot.applyAll, assignments, slot, Deployment.initial")
            genesis = "(Genesis.apply (slot layout) assignments sender (Deployment.initial addr access))"
            field_owners = {key[1]: "sender" for key, n in pairs if isinstance(key, tuple) and n}
            addresses += "\n".join(auto_totals.preserve(image, genesis, owners, extra, initial=True,
                                                        field_owners=field_owners)) + "\n"
        bank_defs = ""
        initial_proof = "omega"
        if image.totals or image.individual:
            initial_proof = "(repeat' apply And.intro) <;> first | assumption | exact True.intro | omega"
        if image.individual:
            bank_defs = " banks, List.filterMap,"
            initial_proof += (" | (intro owner within; by_cases same : owner = sender <;> "
                              "simp (disch := omega) [*, ite_eq_left, ite_eq_right] <;> omega)")
        execute = "rfl" if not owners else """simp [spec, Contract.initializer, Method.execute,
      Signature.accepts, Ty.fits, DSL.Frame.step, DSL.Frame.apply, enabled, Change.update, Expr.key,
      Expr.eval, DSL.Frame.close, underfunded, Equation.underfunded, equation, Update.target,
      Method.outputValue, Expr.output, List.foldlM, List.zip, bind, Option.bind, pure]"""
        init_equations = "\n".join(field_equations(image, "    ", initial=True, owners=owners))
        init_equations = "  · unfold DSL.Equations\n" + init_equations if image.banks else """  · apply namedEquations (l := layout) rfl
    · simp [layout, Update.target]
    · intros; rfl
    · simp [layout, state, List.lookup, equation, Equation.holds, Update.target, empty,
        Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, Storage.State.store, slot, Deployment.initial,
        Storage.State.touch]"""
        yield f"""def creation : Bytes := {seq(init)}
def assignments : Genesis := ⟨{callers}, {fixed}, {endowed}⟩

theorem verified : Verified source spec layout assignments creation code := by
  refine ⟨parsed, Genesis.run (by {closed}) (by {closed}), ?_, runtime, by {closed}, by {closed}⟩
  intro sender addr access valid
  dsimp only
{addresses}  have good : Good spec layout
      (Genesis.apply (slot layout) assignments sender (Deployment.initial addr access)) := by
    constructor
    · simp [Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, Storage.State.Valid, Storage.State.store,
        Deployment.initial, Storage.State.touch, slot, layout, List.lookup, modulus]
      all_goals intro k _ <;> repeat' first | split | decide | omega
    · simp [Genesis.apply, Genesis.Endow.apply, Genesis.scalars, Genesis.stamp, Proof.Inventory.Boot.applyAll, assignments, spec, Contract.invariant, Ty.fits,
        Invariant.holdsAt,{bank_defs} Expr.eval, state, layout, slot, List.lookup, Storage.State.store,
        Storage.State.touch, Deployment.initial, bind, Option.bind, pure, valid, *]
      all_goals try simp (disch := omega) only [ite_eq_right, ite_eq_left]
      all_goals {initial_proof}
  refine ⟨⟨dispatch.valid,decide_eq_true valid,{{result := .success 0, updates := {updates}}},
    ?_,rfl,?_,good.2⟩,good⟩
  · {execute}
{init_equations}

#print axioms verified"""
    if creation_limit is not None:
        yield f"theorem creationBound : {subject} {creation_limit} := verified.creationGas (by decide +kernel)"
    yield "end Hence.Generated"
