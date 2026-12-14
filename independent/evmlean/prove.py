"""Produce untrusted Lean proof terms for acyclic, byte-oriented library frames.

The emitted theorem depends only on literal bytes. Both branch arms, every
computed immediate and stack update, the instruction fees and jump markers
are checked by Lean. Run through run.py to verify the resulting theorem.
"""

from pathlib import Path
import argparse
import re

CALC = {
    0x01: ("add", "({}+{})%modulus"),
    0x02: ("mul", "({}*{})%modulus"),
    0x03: ("sub", "({}+modulus-{})%modulus"),
    0x04: ("div", "{}/{}"),
    0x06: ("rem", "if {1} = 0 then 0 else {0}%{1}"),
    0x09: ("ternary", "if {2} = 0 then 0 else ({0}*{1})%{2}"),
    0x10: ("lt", "flag ({} < {})"),
    0x11: ("gt", "flag ({} > {})"),
    0x14: ("equal", "flag ({} = {})"),
    0x15: ("zero", "flag ({} = 0)"),
    0x16: ("band", "{} &&& {}"),
    0x17: ("bor", "{} ||| {}"),
    0x18: ("bxor", "{} ^^^ {}"),
    0x19: ("invert", "modulus-1-{}"),
    0x1A: ("byte", "byteAt {} {}"),
    0x1B: ("left", "if {0} < 256 then ({1} <<< {0})%modulus else 0"),
    0x1C: ("right", "{1} >>> {0}"),
}
FEES = {2: 5, 4: 5, 6: 5, 9: 8, 0x34: 2, 0x36: 2, 0x38: 2, 0x50: 2,
        0x58: 2, 0x5B: 1, 0x5F: 2}


class Proof:
    def __init__(self, code):
        self.code = code
        self.targets = set()
        self.lines = []
        self.calculations = {}

    def options(self, target):
        # Reconstruct one finite index expression, keeping its input arbitrary.
        # The Lean maskCases proof subsequently verifies this finite image.
        index = None

        def expr(word):
            nonlocal index
            if word.isdecimal():
                return word, lambda _: int(word)
            if word not in self.calculations:
                raise ValueError(f"unbounded jump target depending on {word}")
            op, args = self.calculations[word]
            if op == 0x16 and index is None:
                k = next(j for j, arg in enumerate(args) if arg.isdecimal())
                index = args[1-k], int(args[k]), "maskCases" if k == 1 else "maskCasesLeft"
                if index[1] >= 256:
                    raise ValueError("index mask exceeds 8 bits")
                return "hit", lambda n: n
            operations = {1: int.__add__, 2: int.__mul__, 3: int.__sub__, 0x17: int.__or__,
                          0x1B: lambda a, b: b << a if a < 256 else 0}
            if op not in operations:
                raise ValueError(f"unsupported arithmetic {op:#x} in jump table")
            a, x = expr(args[0])
            b, y = expr(args[1])
            template = CALC[op][1].format(a, b)
            return f"({template})", lambda n: operations[op](x(n), y(n)) % (1 << 256)

        formula, value = expr(target)
        if index is None:
            raise ValueError("missing jump mask")
        src, mask, lemma = index
        targets = sorted({value(k & mask) for k in range(mask + 1)})
        if len(targets) > 4:
            raise ValueError("more than four computed jumps")
        return src, mask, formula, targets, lemma


    def visit(self, pc=0, stack=(), memory="[]", seen=frozenset(), indent="  "):
        stack = list(stack)

        def emit(line):
            self.lines.append(indent + line)

        while True:
            if pc in seen or pc >= len(self.code):
                raise ValueError(f"cycle or missing halt at pc {pc}")
            seen = seen | {pc}
            op = self.code[pc]
            loc = pc
            pc += 1
            fee = FEES.get(op, 3)
            if op in (0xF3, 0xFD):
                reverted = "true" if op == 0xFD else "false"
                length = "decide +kernel" if memory.startswith("rt.drop") else "simp"
                emit(f"exact halt {reverted} rfl (by {length}) (by simp)")
                return
            if op in (0x56, 0x57):
                target = stack.pop(0)
                if not target.isdecimal() and op == 0x56:
                    src, mask, formula, choices, lemma = self.options(target)
                    self.targets.update(choices)

                    def alternatives(index):
                        return " ∨ ".join(f"{index} = {d}" for d in choices)

                    emit(f"have choices : {alternatives(target)} :=")
                    emit(f"  {lemma} {src} {mask} (P:=fun hit => {alternatives(formula)}) "
                         "(by decide +kernel)")
                    emit("rcases choices with " + " | ".join("eq" for _ in choices))
                    for d in choices:
                        emit(f"· apply jumpAt eq rfl target{d} (by simp)")
                        self.visit(d, stack, memory, seen, indent + "  ")
                    return
                dest = int(target)
                self.targets.add(dest)
                if op == 0x57:
                    stack.pop(0)
                    emit(f"apply branch rfl target{dest} (by simp)")
                    emit("·")
                    self.visit(pc, stack, memory, seen, indent + "  ")
                    emit("·")
                    self.visit(dest, stack, memory, seen, indent + "  ")
                    return
                emit(f"apply jump rfl target{dest} (by simp)")
                pc = dest
                continue
            if op == 0x59:
                stack.insert(0, "32")
                emit("apply wordSize rfl (by simp)")
                continue
            if op == 0x39:
                stack.pop(0)
                src = int(stack.pop(0))
                stack.pop(0)
                memory = f"rt.drop {src}"
                emit("apply copy rfl (by simp) (by decide +kernel) (by decide)")
                continue
            if op == 0x52:
                stack.pop(0)
                memory = f"write 32 {stack.pop(0)}"
                emit("apply store rfl (by simp)")
                continue
            if 0x60 <= op <= 0x7F:
                size = op - 0x5F
                val = int.from_bytes(self.code[pc:pc + size], "big")
                pc += size
                if val >= 256 and self.code[pc:pc + 1] not in (b"\x56", b"\x57"):
                    emit(f"let w{loc} : Nat := FormalEVM.EVM.read {size} (rt.drop {loc+1})")
                    stack.insert(0, f"w{loc}")
                else:
                    stack.insert(0, str(val))
                rule = (f"push {op} .PUSH{size} {size} rfl rfl rfl (by decide) "
                        "(by decide) (by decide +kernel)")
            elif op in (0x34, 0x35, 0x36, 0x38, 0x58):
                name, expr = {0x34: ("value", "i.value"), 0x36: ("size", "i.data.length"),
                              0x38: ("codeSize", "rt.length"), 0x58: ("location", str(loc)),
                              0x35: ("load", "")}[op]
                if op == 0x35:
                    expr = f"FormalEVM.EVM.read 32 (i.data.drop {stack.pop(0)})"
                emit(f"let w{loc} : Nat := {expr}")
                stack.insert(0, f"w{loc}")
                rule = f"context .{name} rfl (by simp)"
            else:
                if op == 0x5F:
                    name = "push0"
                    stack.insert(0, "0")
                elif op == 0x5B:
                    name = "jumpdest"
                elif op == 0x50:
                    name = "pop"
                    stack.pop(0)
                elif 0x80 <= op <= 0x8F:
                    n = op - 0x7F
                    name = f"dup{n}"
                    stack.insert(0, stack[n - 1])
                elif 0x90 <= op <= 0x9F:
                    n = op - 0x8F
                    name = f"swap{n}"
                    stack[0], stack[n] = stack[n], stack[0]
                elif op in CALC:
                    name, expr = CALC[op]
                    arity = {0x15: 1, 0x19: 1, 0x09: 3}.get(op, 2)
                    args, stack = stack[:arity], stack[arity:]
                    self.calculations[f"w{loc}"] = op, args
                    emit(f"let w{loc} : Nat := {expr.format(*args)}")
                    stack.insert(0, f"w{loc}")
                else:
                    raise ValueError(f"unsupported opcode {op:#x} at pc {loc}")
                rule = f"simple .{name} rfl (by simp)"
            state = f"⟨{pc},[{','.join(stack)}],{memory}⟩"
            emit(f"refine proceed (fee:={fee}) (b:={state}) rfl (by simp) ({rule}) ?_")

    def render(self, name, constructor=False):
        if not re.fullmatch("[A-Z][a-zA-Z0-9_]*", name):
            raise ValueError(f"invalid library name {name}")
        if constructor:
            name += ".Constructor"
        self.visit()
        targets = "\n".join(f"private theorem target{n} : Destination rt {n} := "
                            "by constructor <;> decide +kernel" for n in sorted(self.targets))
        if len(self.targets) > 1:
            pc = 0
            dests = []
            while pc < len(self.code):
                op = self.code[pc]
                if op == 0x5B:
                    dests.append(f".ofNat {pc}")
                pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
            targets = (f"private theorem table : Ethereum.EVM.D_J ⟨rt.toArray⟩ 0 = "
                       f"#[{','.join(dests)}] := by decide +kernel\n\n")
            targets += "\n".join(f"private theorem target{n} : Destination rt {n} := "
                                 "⟨by decide +kernel,by rw [table]; decide +kernel⟩"
                                 for n in sorted(self.targets))
        imports = "" if constructor else (
            "-- Untrusted producer: independent/evmlean/prove.py\n"
            "import Inputs\nimport Copy\nimport Table\n")
        return f"""{imports}namespace FormalEVM.Bridge.Pure.{name}
open FormalEVM.EVM
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def rt : Bytes := {list(self.code)}

{targets}

theorem runtime : Equivalent rt := by
  apply checked (by decide +kernel)
  intro i
{chr(10).join(self.lines)}

end FormalEVM.Bridge.Pure.{name}
"""


def proofs(name, runtime, creation=None):
    """Generate separately delimited constructors to keep private names local."""
    module = Proof(runtime).render(name)
    if creation is not None:
        module += "\n" + Proof(creation).render(name, constructor=True)
    return module


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("name")
    cli.add_argument("runtime", type=Path)
    cli.add_argument("--creation", type=Path)
    args = cli.parse_args()
    print(proofs(args.name, bytes.fromhex(args.runtime.read_text()),
                 bytes.fromhex(args.creation.read_text()) if args.creation else None), end="")
