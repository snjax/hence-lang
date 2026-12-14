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
                emit(f"exact halt {reverted} rfl (by simp) (by simp)")
                return
            if op in (0x56, 0x57):
                dest = int(stack.pop(0))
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
                    emit(f"let w{loc} : Nat := {expr.format(*args)}")
                    stack.insert(0, f"w{loc}")
                else:
                    raise ValueError(f"unsupported opcode {op:#x} at pc {loc}")
                rule = f"simple .{name} rfl (by simp)"
            state = f"⟨{pc},[{','.join(stack)}],{memory}⟩"
            emit(f"refine proceed (fee:={fee}) (b:={state}) rfl (by simp) ({rule}) ?_")

    def render(self, name):
        if not re.fullmatch("[A-Z][a-zA-Z0-9_]*", name):
            raise ValueError(f"invalid library name {name}")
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
        return f"""-- Untrusted producer: independent/evmlean/prove.py
import Inputs
import Output
namespace FormalEVM.Bridge.Pure.{name}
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


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("name")
    cli.add_argument("runtime", type=Path)
    args = cli.parse_args()
    print(Proof(bytes.fromhex(args.runtime.read_text())).render(args.name), end="")
