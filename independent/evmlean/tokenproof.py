"""Produce Lean proofs for the token's stateful, acyclic frames.

Values kept across block boundaries are arbitrary Nat unless literal. The
proof checks the actual instruction at each PC, the entire JUMPDEST table
and all 32 possible entries of the token's dispatch table. No test vectors
or assumptions about call arguments or storage values are used.
"""

from pathlib import Path
from prove import CALC, FEES


class Token:
    def __init__(self, code, *, region=False):
        self.region = region
        self.code = code
        self.blocks = {}
        self.targets = set()
        self.lines = []

    def visit(self, pc=0, values=()):
        key = (pc, tuple(v if v.isdecimal() else None for v in values))
        params = [v for v in values if not v.isdecimal()]
        if key in self.blocks:
            return " ".join([self.blocks[key], "h", "i", *params])
        node = f"node{len(self.blocks)}"
        self.blocks[key] = node
        stack = [v or f"x{k}" for k, v in enumerate(key[1])]
        args = [v for v in stack if v.startswith("x")]
        arguments = f" ({' '.join(args)} : Nat)" if args else ""
        prop = "Region" if self.region else "Complete"
        lines = [f"private theorem {node} (h : Hash64) (i : Input){arguments} :",
                 f"    {prop} rt i {pc} [{','.join(stack)}] := by"]

        def emit(line):
            lines.append("  " + line)

        while True:
            loc = pc
            op = self.code[pc]
            pc += 1
            fee = FEES.get(op, 3)
            if self.region and op in (0x30, 0x5D, 0xF3, 0xFD):
                emit("exact boundary (by intro m e st g guard next after eq; cases eq)")
                break
            if op in (0xF3, 0xFD):
                emit(f"exact halt {str(op == 0xFD).lower()} rfl (by simp)")
                break
            if op in (0x56, 0x57):
                target = stack.pop(0)
                if not target.isdecimal():
                    if loc != 46 or op != 0x56:
                        raise ValueError(f"unknown dynamic jump at {loc}")
                    choices = sorted({2 * b for b in self.code[6:38]})
                    self.targets.update(choices)

                    def alternatives(x):
                        return " ∨ ".join(f"{x} = {n}" for n in choices)

                    emit("have index : w41 < 32 := small (i.data.drop 0)")
                    constant = int.from_bytes(self.code[6:38], "big")
                    self.lines.extend([
                        "private theorem small (d : Bytes) : FormalEVM.EVM.read 32 d >>> 224 >>> 27 < 32 := by",
                        "  rw [selector,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]",
                        "  exact FormalEVM.EVM.read_lt 4 d", "",
                        f"private def dispatch (j : Nat) := if 1 < 256 then (byteAt j {constant} <<< 1) % modulus else 0",
                        f"private theorem finiteTable : ∀ j ∈ List.range 32, {alternatives('dispatch j')}"
                        " := by decide +kernel", ""])
                    theorem = ["private theorem hashed (h : Hash64) (i : Input) (w4 w45 : Nat)",
                               f"    (choices : {alternatives('w45')}) : Complete rt i {loc} [w45,w4] := by",
                               "  rcases choices with " + " | ".join("eq" for _ in choices)]
                    for d in choices:
                        theorem.append(f"  · exact viaJump eq rfl target{d} (by simp) ({self.visit(d, stack)})")
                    self.lines.extend([*theorem, ""])
                    emit("exact hashed h i w4 w45 (finiteTable w41 (List.mem_range.mpr index))")
                else:
                    d = int(target)
                    self.targets.add(d)
                    if op == 0x57:
                        stack.pop(0)
                        emit(f"exact branch rfl target{d} (by simp) ({self.visit(pc, stack)})"
                             f" ({self.visit(d, stack)})")
                    else:
                        emit(f"exact jump rfl target{d} (by simp) ({self.visit(d, stack)})")
                break
            if op in (0x20, 0x33, 0x54, 0x59):
                rule, arity = {0x20: ("hash64 h", 2), 0x33: ("caller", 0), 0x54: ("sload", 1),
                               0x59: ("msize", 0)}[op]
                del stack[:arity]
                emit(f"apply {rule} rfl (by simp); intro w{loc}")
                stack.insert(0, f"w{loc}")
                continue
            if op in (0x52, 0x55, 0x39, 0xA2, 0xA3):
                rule, arity, extra = {0x52: ("mstore", 2, " (by decide)"),
                                      0x55: ("sstore", 2, ""),
                                      0x39: ("codecopy", 3, " (by decide +kernel) (by decide) (by decide)"),
                                      0xA2: ("log2", 4, " (by decide) (by decide)"),
                                      0xA3: ("log3", 5, " (by decide) (by decide)")}[op]
                del stack[:arity]
                emit(f"apply {rule} rfl (by simp){extra}")
                continue
            if 0x60 <= op <= 0x7F:
                n = op - 0x5F
                val = int.from_bytes(self.code[pc:pc+n], "big")
                pc += n
                if val >= 65536:
                    emit(f"let w{loc} : Nat := {val}")
                    stack.insert(0, f"w{loc}")
                else:
                    stack.insert(0, str(val))
                emit(f"apply push {op} .PUSH{n} {n} rfl rfl rfl (by decide) (by decide)"
                     " (by decide +kernel) (fun _ => rfl) (by simp)")
                continue
            rule = "simple"
            if op in (0x34, 0x35, 0x36):
                rule = "context"
                name, expr = {0x34: ("value", "i.value"), 0x36: ("size", "i.data.length"),
                              0x35: ("load", "")}[op]
                if op == 0x35:
                    expr = f"FormalEVM.EVM.read 32 (i.data.drop {stack.pop(0)})"
                emit(f"let w{loc} : Nat := {expr}")
                stack.insert(0, f"w{loc}")
            elif op == 0x5F:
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
            emit(f"refine {rule} (fee:={fee}) (next:=[{','.join(stack)}]) .{name}"
                 " rfl (by simp) (fun _ => rfl) (by simp) ?_")
        self.lines.extend([*lines, ""])
        return " ".join([node, "h", "i", *params])

    def render(self, name):
        self.visit()
        pc = 0
        dests = []
        while pc < len(self.code):
            op = self.code[pc]
            if op == 0x5B:
                dests.append(pc)
            pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
        targets = "\n".join(f"private theorem target{n} : Pure.Destination rt {n} := "
                            "⟨by rw [localJumps]; decide +kernel,by rw [table]; decide +kernel⟩"
                            for n in sorted(self.targets))
        return f"""namespace FormalEVM.Bridge.Slots.{name}
open FormalEVM.EVM
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option linter.unusedVariables false

def rt : Bytes := {list(self.code)}

private theorem localJumps : jumpdests rt = {list(reversed(dests))} := by decide +kernel
private theorem table : Ethereum.EVM.D_J ⟨rt.toArray⟩ 0 =
    #[{','.join(f'.ofNat {n}' for n in dests)}] := by rw [scanEq]; decide +kernel

{targets}

{chr(10).join(self.lines)}
theorem equivalent : Equivalent rt :=
  checked (by decide +kernel) (node0 FormalEVM.Bridge.Keccak.verified)

end FormalEVM.Bridge.Slots.{name}
"""


def proofs(path):
    parts = ["import Hash\nimport Logs\nimport Terminal\nimport Scan\n"]
    for name in ("runtime", "creation"):
        data = (path / f"token.{name}.hex").read_text().strip().removeprefix("0x")
        parts.append(Token(bytes.fromhex(data)).render("Token." + name.title()))
    return "\n".join(parts)


if __name__ == "__main__":
    print(proofs(Path(__file__).resolve().parents[2] / "backend"), end="")


def pool_proofs(path):
    """Prove the pool's maximal Storage.Path regions between external instructions."""
    data = (path / "v1.runtime.hex").read_text().strip().removeprefix("0x")
    builder = Token(bytes.fromhex(data), region=True)
    entries = []
    for pc, arity in [(87, 1), (108, 0), (134, 0), (152, 0),
                      (183, 0), (205, 0), (227, 0), (251, 0), (275, 0),
                      (292, 3), (389, 0), (458, 2), (486, 7), (688, 6), (757, 1)]:
        args = [f"x{k}" for k in range(arity)]
        call = builder.visit(pc, args).replace(" h ", " Keccak.verified ")
        params = f" ({' '.join(args)} : Nat)" if args else ""
        entries.append(f"theorem at{pc} (i : Input){params} : Region rt i {pc} [{','.join(args)}] := {call}")
    targets = [f"private theorem target{dest} : Pure.Destination rt {dest} := "
               f"ERC20.Pool.destination (by rw [V1.destinations]; decide)"
               for dest in sorted(builder.targets)]
    return f"""import Hash
import Logs
import StoragePath
import PoolEntry

namespace FormalEVM.Bridge.Slots.Pool
open FormalEVM.EVM
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option linter.unusedVariables false

local notation "rt" => V1.code

{chr(10).join(targets)}

{chr(10).join(builder.lines)}

{chr(10).join(entries)}

end FormalEVM.Bridge.Slots.Pool
"""
