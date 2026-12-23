"""Untrusted symbolic execution for local EVM fragments. Lean rechecks each step."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOKEN = ROOT / "backend/token.runtime.hex"
IMPORTS = ("Hence.Token.Address", "Hence.Token.Reads", "Hence.Proof.Blocks")


def read_code(path):
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def boundaries(code):
    pc = 0
    while pc < len(code):
        yield pc
        pc += 1 + (code[pc] - 0x5f if 0x60 <= code[pc] <= 0x7f else 0)
    yield pc


# Opcodes at which the surrounding proof takes over from Storage.Plain.
# MSTORE is handled separately here because these paths keep memory opaque.
BREAKS = {
    0x00, 0x30, 0x42, 0x47,             # STOP, ADDRESS, TIMESTAMP, SELFBALANCE
    0x52, 0x54, 0x55, 0x5a, 0x5c, 0x5d,  # MSTORE, SLOAD, SSTORE, GAS, TLOAD, TSTORE
    *range(0xa0, 0xa5),                   # LOG0..LOG4
    0xf1, 0xf3, 0xfa, 0xfd,               # CALL, RETURN, STATICCALL, REVERT
}


def plain_runs(code, pcs, end):
    """Nonempty runs in a single labelled region. Include the closing jump."""
    start = pcs[0]
    for i, pc in enumerate(pcs):
        op = code[pc]
        if op in (0x56, 0x57):
            yield start, pc + 1
            start = pc + 1
        elif op in BREAKS:
            stop = pc
            # A literal offset belongs to the separate memory-write step.
            if op == 0x52 and start < pc and 0x5f <= code[pcs[i-1]] <= 0x7f:
                stop = pcs[i-1]
            if start < stop:
                yield start, stop
            start = pc + 1
    if start < end:
        yield start, end


def resolve(code, labels, fragments):
    """Resolve label pairs or numbered straight-line runs in the linked bytes."""
    pcs = list(boundaries(code))
    index = {pc: i for i, pc in enumerate(pcs)}
    if pcs[-1] != len(code):
        raise ValueError("truncated PUSH in runtime")
    if not isinstance(labels, dict) or any(type(pc) is not int or pc not in index
                                           for pc in labels.values()):
        raise ValueError("expected labels at instruction boundaries")
    anchors = sorted({*labels.values(), len(code)})
    runs = {a: list(plain_runs(code, pcs[index[a]:index[b]], b))
            for a, b in zip(anchors, anchors[1:])}
    for name, label, stop, *args in fragments:
        if not isinstance(label, str) or label not in labels:
            raise ValueError(f"{name}: unknown label {label!r}")
        start = labels[label]
        if isinstance(stop, str) and stop in labels:
            end = labels[stop]
        elif isinstance(stop, dict) and stop.keys() == {"run"}:
            run = stop["run"]
            choices = runs.get(start, [])
            if type(run) is not int or not 0 <= run < len(choices):
                raise ValueError(f"{name}: no run {run!r} at {label}")
            start, end = choices[run]
        else:
            raise ValueError(f"{name}: unknown end label or run {stop!r}")
        if start >= end:
            raise ValueError(f"{name}: expected a nonempty forward interval")
        yield name, start, end, *args


def mem_cost(words):
    return 3 * words + words * words // 512


def binary(op, x, y):
    if op == 0x06:
        return f"(if {y} = 0 then 0 else {x} % {y})"
    if op == 0x1a:
        return f"(byteAt {x} {y})"
    if op == 0x1b:
        return f"(if {x} < 256 then ({y} <<< {x}) % modulus else 0)"
    if op == 0x1c:
        return f"({y} >>> {x})"
    operator = {1: "+", 2: "*", 3: "+ modulus -", 4: "/", 0x16: "&&&", 0x17: "|||", 0x18: "^^^"}[op]
    expr = f"({x} {operator} {y})"
    return f"({expr} % modulus)" if op in (1, 2, 3) else expr


def stack_shapes():
    """Symbolic effect for every reusable pure instruction. Lean checks each
    emitted equation once against Storage.step at arbitrary pc and stack tail."""
    for op in (1, 2, 3, 4, 6, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c):
        yield op, 2, [binary(op, "v0", "v1")], 5 if op in (2, 4, 6) else 3
    yield 9, 3, ["(if v2 = 0 then 0 else (v0*v1)%v2)"], 8
    for op, rel in ((0x10, "<"), (0x11, ">"), (0x14, "=")):
        yield op, 2, [f"flag (v0 {rel} v1)"], 3
    yield 0x15, 1, ["flag (v0 = 0)"], 3
    yield 0x19, 1, ["(modulus-1-v0)"], 3
    for op, expr in ((0x33, "e.caller"), (0x34, "i.value"), (0x36, "i.data.length"),
                     (0x38, "c.length"), (0x58, "pc"), (0x59, "(32*words m.length)"), (0x5f, "0")):
        yield op, 0, [expr], 2
    yield 0x35, 1, ["read 32 (i.data.drop v0)"], 3
    yield 0x50, 1, [], 2
    yield 0x5b, 0, [], 1
    for n in range(16):
        vs = [f"v{i}" for i in range(n+1)]
        yield 0x80+n, n+1, [vs[-1], *vs], 3
        yield 0x90+n, n+2, [f"v{n+1}", *vs[1:], "v0"], 3


SHAPES = {op: (size, stack, gas) for op, size, stack, gas in stack_shapes()}


# Entry certificates use EVM.Path, which precedes the storage context.
# Keep the stack transformer and the Lean statements on the same table.
ENTRY = {k: shape for k, shape in SHAPES.items()
         if k in (0x10, 0x11, 0x14, 0x15, 0x16, 0x17, 0x18, 0x1c,
                  0x34, 0x35, 0x36, 0x50, 0x5b, 0x5f) or 0x80 <= k <= 0x9f}


def entry_rules():
    chunks = ["""-- Generated by scripts/segments.py. Reusable rules for pure ABI paths.
import Hence.EVM.Machine

namespace Hence.IR.Entry
open EVM
variable {c : Bytes} {i : Input} {pc : Nat} {xs : List Nat} {m : Bytes}

theorem deny (h : (c[pc]?.getD 0).toNat = 0xfd) :
    step c i ⟨pc,0::0::xs,[]⟩ = .halt 0 true [] := by
  unfold step
  rw [h] <;> rfl

"""]
    for op, (size, result, gas) in ENTRY.items():
        args = [f"v{i}" for i in range(size)]
        names = "{" + " ".join(args) + " : Nat} " if args else ""
        chunks.append(f"""theorem op{op:02x} {names}(h : (c[pc]?.getD 0).toNat = 0x{op:02x}) :
    step c i ⟨pc,{'::'.join(args+['xs'])},m⟩ =
      .next {gas} ⟨pc+1,{'::'.join(result+['xs'])},m⟩ := by
  unfold step
  rw [h] <;> rfl

""")
    return "".join(chunks) + "end Hence.IR.Entry\n"


def stack_rules():
    header = """-- Generated by scripts/segments.py. Each opcode is checked on an open stack.
import Hence.EVM.Storage
import Hence.IR.Checked.Plain
import Hence.Proof.WordStore

namespace Hence.IR.Region
open EVM
variable {c : Bytes} {i : Input} {e : Storage.Env} {s : Storage.State} {pc : Nat}
  {xs : List Nat} {m : Bytes}

"""
    def stack(values):
        return "::".join([*values, "xs"])

    chunks = [header]
    for op, (size, result, gas) in SHAPES.items():
        args = [f"v{i}" for i in range(size)]
        names = "{" + " ".join(args) + " : Nat} " if size else ""
        chunks.append(f"""theorem op{op:02x} {names}(h : (c[pc]?.getD 0).toNat = 0x{op:02x}) :
    Storage.step c i e ⟨pc,{stack(args)},m⟩ s =
      .next {gas} 0 ⟨pc+1,{stack(result)},m⟩ s := by
  unfold Storage.step EVM.step
  rw [h] <;> rfl

""")
    return "".join(chunks) + "end Hence.IR.Region\n"


class Region:
    """Bind a symbolic path to a concrete image once, before replaying its steps.

    The opcode and immediate facts come from IR.Region.sees. Localizing code
    keeps unification and the kernel from traversing a long list for every
    step. Each branch still needs its own jumpdest membership proof.
    """

    def __init__(self):
        self.insns = []
        self.facts = []
        self.destination = None
        self.jump_arg = None

    def opcode(self, op):
        fact = f"op{len(self.insns)}"
        self.insns.append(f".op {op}")
        self.facts.append(fact)
        return fact

    def step(self, op, proof, literal):
        if 0x60 <= op <= 0x7f:
            index = len(self.insns)
            fact = f"op{index}"
            width = op - 0x5f
            self.insns.append(f".lit {width} {literal}")
            value = f"v{index}"
            # For a symbolic operand the RHS is the very read performed by
            # PUSH, so simplification reduces the payload equation to True.
            if isinstance(literal, str):
                self.facts.append(f"⟨{fact}, _⟩")
                value = "rfl"
            else:
                self.facts.append(f"⟨{fact}, {value}⟩")
            if width <= 2:
                lemma = "Proof.Steps.push1" if width == 1 else "IR.Region.push2"
                return f"(Storage.step_next ({lemma} {fact} {value}))"
            return f"(Storage.step_next (IR.Checked.pushWide (n := {width}) (by decide) {fact} {value}))"
        fact = self.opcode(op)
        if proof == "rfl":
            if op not in SHAPES:
                raise ValueError(f"no registered symbolic rule for opcode {op:#x}")
            return f"(IR.Region.op{op:02x} {fact})"
        # The first argument discharged by rfl in a specialized rule is
        # its opcode. Memory and stack equalities remain checked separately.
        return proof.replace("rfl", fact, 1)

    def prefix(self, start, *, scan):
        # The sequential checker drops the prefix once. scan_drop connects
        # it to the same byte and PUSH facts as the native checker.
        check = "rw [← IR.Region.scan_drop]; decide +kernel" if scan else "native_decide"
        out = [f"  have facts : IR.Region.sees code {start} [{', '.join(self.insns)}] = true := by {check}"]
        locals_ = "facts"
        if self.jump_arg:
            locals_ += " " + self.jump_arg
        if self.destination is not None:
            out.append(f"  have target : {self.destination} ∈ jumpdests code := by rw [destinations]; decide")
            locals_ += " target"
        return out + [
            f"  generalize code = code at {locals_} ⊢",
            "  simp only [IR.Region.sees, Bool.and_eq_true, decide_eq_true_eq] at facts",
            f"  obtain ⟨{', '.join(self.facts)}, _⟩ := facts"]


def segment(name, start, end, stack, memory=(), *, code, token=False, scratch_store=False, word_store=False,
            native_region=False, scan_region=False, fees=None, memories=None, frames=None, outputs=None,
            symbolic_wide=False):
    """Emit a lemma for [start,end), optionally recording its Storage.Plain fee by name.
    Stack names are top first, memory low first."""
    if not (0 <= start < end <= len(code)) or not {start, end} <= set(boundaries(code)):
        raise ValueError(f"{name}: expected instruction boundaries, got [{start},{end})")
    stack = stack.split()
    mem = list(memory)
    scratch = mem[:1] == ["scratch"]
    if scratch:
        mem.pop(0)
    suffix = scratch and mem[-1:] == ["*tail"]
    if suffix:
        mem.pop()
    if any(not (x.isalpha() or x.isdecimal()) for x in stack + ([] if mem == ["*"] else mem)):
        raise ValueError(f"{name}: expected names or decimal literals")
    pc, fee, lines = start, 0, []
    if scan_region and native_region:
        raise ValueError("choose one region checker")
    region = Region() if native_region or scan_region else None
    minimum = 0
    constraints = []
    wide = bytes.fromhex("5f1982820991028082109080920303")
    sat = bytes.fromhex("81811191900302")
    ge = bytes.fromhex("8281109214919210151617")
    params = list(dict.fromkeys(s for s in stack + mem if s.isalpha()))
    binder = f" ({' '.join(params)} : Nat)" if params else ""
    if mem == ["*"]:
        binder += " (m : Bytes)"

    if suffix:
        binder += " (tail : List Nat)"

    def memexpr():
        if suffix:
            return "scratch ([" + ",".join(mem) + "] ++ tail)"
        if scratch:
            return "scratch [" + ",".join(mem) + "]"
        return "m" if mem == ["*"] else " ++ ".join("write 32 " + v for v in mem) or "[]"

    def frame():
        return f"⟨{pc},[{','.join(stack)}],{memexpr()}⟩"

    entry = frame()

    def require(value, message):
        if not value:
            raise ValueError(f"{name}: {message} at pc {pc-1}")

    def pop():
        require(stack, "stack underflow")
        return stack.pop(0)

    def push(x):
        require(len(stack) < 1024, "stack overflow")
        stack.insert(0, x)

    while pc < end:
        fragment = code[pc:end]
        if fragment.startswith((wide, sat, ge)):
            a, b = pop(), pop()
            if fragment.startswith(wide):
                seq, fn, cost = wide, "widePath", 51
                push(f"({a}*{b}%modulus)")
                push(f"(Wide.high {a} {b})")
                args = f"{a} {b}"
            elif fragment.startswith(sat):
                seq, fn, cost = sat, "satPath", 23
                push(f"({a}-{b})")
                if a.endswith("% modulus)"):
                    bound = "(Nat.mod_lt _ (by decide))"
                elif a.startswith("(read 32 "):
                    bound = "(read_lt 32 _)"
                else:
                    constraints.append(f"(word{pc} : {a} < modulus)")
                    bound = f"word{pc}"
                args = f"{a} {b} {bound}"
            else:
                seq, fn, cost = ge, "gePath", 33
                h, l = pop(), pop()
                push(f"(flag ({h} > {a} ∨ {h} = {a} ∧ {l} ≥ {b}))")
                args = f"{a} {b} {h} {l}"
            fee += cost
            ops = "⟨" + "".join((region.opcode(b) if region else "rfl") + "," for b in seq) + "trivial⟩"
            pc += len(seq)
            lines.append(f"  refine Storage.across (gas := {cost}) (b := {frame()}) (t := s)\n"
                         f"    (Wide.{fn} {ops} {args} (by simp)) (by decide) ?_")
            continue
        op = code[pc]
        pc += 1
        cost, proof, literal = 3, "rfl", None
        if 0x60 <= op <= 0x7f:
            width = op - 0x5f
            literal = int.from_bytes(code[pc:pc + width], "big")
            # Keep configurable operands in the statement and the scan witness
            # alike. The linker may change PUSH data without moving the block.
            if width > 2 and (symbolic_wide or not region):
                literal = f"(read {width} (code.drop {pc}))"
            push(str(literal))
            pc += width
        elif 0x80 <= op <= 0x8f:
            require(len(stack) > op - 0x80, "DUP underflow")
            push(stack[op - 0x80])
        elif 0x90 <= op <= 0x9f:
            j = op - 0x8f
            require(len(stack) > j, "SWAP underflow")
            stack[0], stack[j] = stack[j], stack[0]
        elif op in (1, 2, 3, 4, 6, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c):
            x, y = pop(), pop()
            if op == 3 and word_store and x.isdecimal() and y.isdecimal():
                push(str((int(x) - int(y)) % (1 << 256)))
            else:
                push(binary(op, x, y))
            cost = 5 if op in (2, 4, 6) else 3
        elif op == 0x09:
            a, b, m = pop(), pop(), pop()
            push(f"(if {m} = 0 then 0 else ({a} * {b}) % {m})")
            cost = 8
        elif op in (0x10, 0x11, 0x14, 0x15):
            a = pop()
            b = "0" if op == 0x15 else pop()
            test = {0x10: "<", 0x11: ">"}.get(op, "=")
            push(f"flag ({a} {test} {b})")
        elif op == 0x19:
            push(f"(modulus - 1 - {pop()})")
        elif op == 0x20:
            require((pop(), pop(), len(mem)) == ("0", "64", 2), "expected two-word KECCAK")
            push(f"(mapSlot {mem[0]} {mem[1]})" if token else
                 f"(keccak (write 32 {mem[0]} ++ write 32 {mem[1]}))")
            cost, proof = 42, "(Storage.hashPair rfl)"
        elif op in (0x33, 0x34, 0x36, 0x38, 0x58, 0x59):
            push({0x33: "e.caller", 0x34: "i.value", 0x36: "i.data.length", 0x38: "code.length",
                  0x58: str(pc-1), 0x59: f"(32 * words ({memexpr()} : Bytes).length)"}[op])
            cost = 2
        elif op == 0x35:
            off = pop()
            push(f"(arg i {off})" if token else f"(read 32 (i.data.drop {off}))")
        elif op == 0x50:
            pop()
            cost = 2
        elif op == 0x51:
            off = int(pop())
            if scratch:
                require(off % 32 == 0 and off < len(mem)*32, "MLOAD outside scratch")
                v = mem[off // 32]
                bound = "(by decide)" if v.isdecimal() else f"word{pc}"
                if not v.isdecimal():
                    constraints.append(f"({bound} : {v} < modulus)")
                fits = "(by simp; omega)" if suffix else "(by simp)"
                proof = (f"(Storage.step_next (loadPaid rfl {fits} "
                         f"(scratch_read rfl (by decide) {bound})))")
                push(v)
            else:
                require(mem == ["*"], "MLOAD requires arbitrary allocated memory")
                minimum = max(minimum, off + 32)
                proof = "(Storage.step_next (loadPaid rfl (by omega) rfl))"
                push(f"(read 32 (m.drop {off}))")
        elif op == 0x52:
            off, val = int(pop()), pop()
            n = len(mem) * 32
            require(mem != ["*"] and off % 32 == 0 and (off <= n or scratch), "expected aligned MSTORE")
            if suffix:
                require(off < n, "MSTORE into unknown memory suffix")
            if off > n:
                require(off <= 4096, "split large sparse memory into separate lemmas")
                mem.extend(["0"] * ((off - n) // 32))
            before = mem[:]
            mem[off // 32:off // 32 + 1] = [val]
            cost += mem_cost(len(mem)) - mem_cost(n // 32)
            rewrite = f"(scratch_write _ {off // 32} _)" if scratch and scratch_store else "rfl"
            # Pre-proved word equalities avoid reducing every byte of the
            # existing prefix. Keep older, non-region certificates unchanged.
            if word_store or (region and not scratch and n):
                rules = "Proof.WordStore" if region else "V1.Prepare"
                require(not scratch and off <= n, "expected a full-word store")
                if off == n:
                    rewrite = (f"(by simpa only [List.nil_append] using {rules}.appendWord "
                               "(m := []) (offset := 0) (v := " + val + ") rfl)" if not n else
                               f"({rules}.appendWord (by simp))")
                else:
                    def words(xs):
                        return "(" + (" ++ ".join("write 32 " + v for v in xs) or "[]") + ")"
                    i = off // 32
                    rewrite = (f"({rules}.replaceWord {words(before[:i])} {words(before[i+1:])} "
                               f"{before[i]} (by simp) (by simp [List.append_assoc]) (by simp [List.append_assoc]))")
            if suffix:
                proof = f"(Storage.step_next (storePaid rfl (by simp; omega) (scratch_replace _ {off // 32} _ (by simp <;> omega))))"
            else:
                proof = f"(Storage.mstore (n := {n}) rfl (by simp) (by decide) {rewrite})"
        elif op in (0x56, 0x57):
            require(pc == end, "jump must end fragment")
            dest = pop()
            if op == 0x56:
                pc = dest
                cost, kind = 8, "jump"
            else:
                flag = pop()
                if flag.startswith("flag ("):
                    pc = f"if {flag[6:-1]} then {dest} else {pc}"
                    cost, kind = 10, "branchFlag"
                else:
                    pc = f"if {flag} = 0 then {pc} else {dest}"
                    cost, kind = 10, "branchWord"
            if dest.isalpha():
                if region:
                    region.jump_arg = f"jump{dest}"
                constraints.append(f"(jump{dest} : {dest} ∈ jumpdests code)")
                proof = f"(Storage.{kind} rfl jump{dest})"
            elif region:
                region.destination = dest
                proof = f"(Storage.{kind} rfl target)"
            else:
                proof = f"(Storage.{kind} rfl (by rw [destinations]; decide))"
        elif op == 0x5b:
            cost = 1
        elif op == 0x5f:
            cost = 2
            push("0")
        else:
            raise ValueError(f"{name}: unsupported opcode {op:#x} at pc {pc-1}")
        fee += cost
        if region:
            proof = region.step(op, proof, literal)
            # The step rule already determines its gas and post-state, except
            # where a load/store equality needs the proposed memory or value.
            # Kernel reduction checks gas and stack bounds even on open stacks.
            hints = f" (g := {cost}) (b := {frame()}) (t := s)" if op in (0x51, 0x52) else ""
            lines.append(f"  refine Storage.first{hints} {proof} (of_decide_eq_true rfl) ?_")
        else:
            lines.append(f"  refine Storage.first (g := {cost}) (b := {frame()}) (t := s)\n    {proof} (by simp) ?_")
        if isinstance(pc, str):
            break
    if region:
        lines[:0] = region.prefix(start, scan=scan_region)
    if minimum:
        constraints.append(f"(allocated : {minimum} ≤ m.length)")
    if constraints:
        binder += " " + " ".join(constraints)
    if frames is not None:
        if constraints or mem != ["*"]:
            raise ValueError(f"{name}: continuation needs additional premises")
        frames[name] = (pc, tuple(stack))
    if fees is not None:
        fees[name] = fee
    if memories is not None:
        memories[name] = memexpr()
    if outputs is not None:
        outputs[name] = len(mem)
    return (f"theorem {name} (i : Input) (e : Storage.Env) (s : Storage.State){binder} :\n"
            f"    Storage.Plain code i e {entry} s {fee}\n      {frame()} s := by\n"
            + "\n".join(lines) + "\n  exact Storage.Path.refl _ _\n")


MOVE = [
    ("sender", 373, 378, "dst", []),
    ("start", 378, 386, "dst", []),
    ("receiver", 599, 605, "n src dst", ["*"]),
    ("amount", 605, 611, "n src dst", ["*"]),
    ("keyEmpty", 611, 623, "n src dst", []),
    ("keyFull", 611, 623, "n src dst", ["x", "y"]),
    ("check", 624, 630, "funds k n src dst", ["*"]),
    ("same", 630, 637, "funds k n src dst", ["*"]),
    ("self", 695, 702, "funds k n src dst", ["*"]),
    ("debit", 637, 641, "funds k n src dst", ["*"]),
    ("destKey", 642, 650, "n src dst", ["src", "0"]),
    ("credit", 651, 654, "funds k n src dst", ["*"]),
    ("emitEmpty", 655, 695, "n src dst", []),
    ("emitFull", 655, 695, "n src dst", ["x", "y"]),
]

APPROVAL = [
    ("owner", 501, 506, "dst", []),
    ("spender", 506, 511, "dst", []),
    ("prepare", 511, 540, "dst", []),
    ("topics", 541, 575, "dst", ["n", "root"]),
]


QUOTE = [
    ("key", 458, 460, "asset mode"),
    ("unpack", 461, 480, "packed asset mode"),
    ("reverse", 480, 481, "y x asset mode"),
    ("sender", 481, 485, "x y asset mode"),
    ("guardPool", 486, 491, "pool sender z x y asset mode"),
    ("select", 491, 496, "x y asset mode"),
    ("minimum", 496, 503, "x y asset mode"),
    ("threshold", 503, 514, "x y asset mode"),
    ("clamp", 547, 558, "dx x y asset mode"),
    ("priceIn", 514, 540, "n x y asset mode"),
    ("original", 540, 547, "dy x y asset mode"),
    ("buy", 558, 572, "x y asset mode"),
    ("priceOut", 572, 598, "dy x y asset mode"),
    ("prepare", 598, 602, "dx dy x y asset mode"),
]


def render(namespace, fragments, *, code, imports, token=False, scratch_store=False, labels=None,
           scan_region=False, symbolic_wide=False):
    """Imports must provide code : Bytes and, for JUMP/JUMPI, destinations."""
    if scan_region:
        imports = ["Hence.IR.Scan", "Hence.IR.Region.Steps", *imports]
    deps = "\n".join("import " + module for module in imports)
    chunks = [f"""-- Generated by scripts/segments.py
{deps}

namespace {namespace}
open EVM
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
"""]
    if labels is not None:
        fragments = resolve(code, labels, fragments)
    for entry in fragments:
        chunks.append(segment(*entry, code=code, token=token, scratch_store=scratch_store,
                              scan_region=scan_region, symbolic_wide=symbolic_wide))
    return "\n".join(chunks) + f"\nend {namespace}\n"


def forecast_table(namespace, fragments, *, code, labels, stops=()):
    """Wire straight path certificates to storage and common LP exit templates.

    A row uses the lemma itself to infer successor PC, stack, scratch words,
    state, price and SSTORE threshold. Only its source frame is matched.
    """
    rows, outputs = [], {}

    def row(pc, stack, memory, result):
        rows.append((pc, f"  | {pc}, {stack}, {memory} => {result}"))

    loads, stores = set(), set()
    for name, start, end, stack, memory in fragments:
        stack = stack.split()
        params = [x for x in [*stack, *memory] if x.isalpha()]
        if len(set(params)) != len(params) or "*" in memory or len(memory) > 2:
            raise ValueError(f"{name}: expected independent stack and scratch words")
        segment(name, start, end, " ".join(stack), memory, code=code, outputs=outputs)
        if outputs[name] > 2:
            raise ValueError(f"{name}: at most two scratch words supported")
        ctor = (".more .empty", ".one", ".pair")[outputs[name]]
        scratch = " ".join([(".empty", ".one", ".pair")[len(memory)], *memory])
        args = "".join(" " + v for v in params)
        row(start, "[" + ",".join(stack) + "]", scratch,
            f"some ({ctor} (Paths.{name} i e s{args}))")
        if end < len(code) and code[end] == 0x54:
            loads.add(end)
        if end < len(code) and code[end] == 0x55:
            stores.add(end)

    for pc in loads:
        row(pc, "_::xs", "m", "load (m := m) (by decide +kernel)")
    for pc in stores:
        row(pc, "_::_::xs", "m", "store (m := m) (by decide +kernel)")
    for pc in stops:
        row(pc, "[]", ".empty", "some (.finish (.refl _ _) rfl)")
    row(labels["reject"], "xs", "m", "abort (by decide +kernel)")
    row(labels["reply"], "[v]", ".empty", """some (answer (len := 0) (fee := 6) (tail := [])
      (by decide +kernel) (by decide +kernel) rfl (by decide) (by simp [Scratch.bytes]; rfl))""")
    row(labels["reply"], "[v]", ".pair x y", """some (answer (len := 64) (fee := 3) (tail := write 32 y)
      (by decide +kernel) (by decide +kernel) (by simp [Scratch.bytes]) (by decide) rfl)""")
    row(labels["log"], "[tag,a,b]", ".one n", "emitOne (n := n) (by decide +kernel)")
    row(labels["log"], "[tag,a,b]", ".pair n y", "emit (n := n) (tail := write 32 y) (by decide +kernel)")
    body = "\n".join(r for _, r in sorted(rows))
    return f"""-- Generated by scripts/segments.py
import Hence.IR.Auto.SegmentForecast
import {namespace}.Segments

namespace {namespace}
open EVM IR.Auto.Segment
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def localSegments : Table code := fun i e s =>
  fun
{body}
  | _, _, _ => none

end {namespace}
"""


def generate(spec=None, output=None):
    if spec:
        data = json.loads(spec.read_text())
        code = read_code(spec.parent / data.pop("runtime"))
        if "labels" in data:
            data["labels"] = json.loads((spec.parent / data["labels"]).read_text())
            if not isinstance(data["labels"], dict):
                raise ValueError("expected a JSON object mapping labels to PCs")
        yield output, render(code=code, **data)
    else:
        yield ROOT / "Hence/IR/Region/Steps.lean", stack_rules()
        yield ROOT / "Hence/IR/Region/Entry.lean", entry_rules()
        code = read_code(TOKEN)
        for namespace, fragments in [("Move", MOVE), ("Approval", APPROVAL)]:
            path = ROOT / f"Hence/Token/{namespace}Paths.lean"
            yield path, render("Hence.Token." + namespace, fragments,
                               code=code, imports=IMPORTS, token=True)
        yield ROOT / "Hence/V1/QuotePaths.lean", render(
            "Hence.V1.Quote", QUOTE, code=read_code(ROOT / "backend/v1.runtime.hex"),
            imports=["Hence.V1.Code", "Hence.Proof.Blocks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="reject stale generated proofs")
    parser.add_argument("--spec", type=Path, help="JSON with runtime, namespace, imports and fragments")
    parser.add_argument("--output", type=Path, help="Lean module to generate for --spec")
    args = parser.parse_args()
    if bool(args.spec) != bool(args.output):
        parser.error("--spec and --output are used together")
    for path, generated in generate(args.spec, args.output):
        if args.check:
            if path.read_text() != generated:
                raise SystemExit(f"Stale certificate: {path}")
        else:
            path.write_text(generated)
