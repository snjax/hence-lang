"""Recover IR.Auto.FrameProof.Chain proposals from linked pure EVM subroutines.

The outer return address lives just below the tracked stack. Pure calls
preserve that suffix. Every callee, including its bytes and actual stacked
return PC, still has to pass the independent Lean checker.
"""
from dataclasses import dataclass

if __package__:
    from . import checked, generate, lift as paths, lift_emit, lift_kernel
else:
    import checked, generate, lift as paths, lift_emit, lift_kernel


# IR.Checked.Ops.check bounds the input of each op. JUMP consumes its own
# destination, which may briefly be stacked above these 21 data words.
WIDTH = 21
PICK = bytes(generate.OPS[word] for word in checked.GUARDS["PICK"].split())
PLAIN = {generate.OPS[k]: k.lower() for k in ("ADD", "SUB", "DIV", "LT", "GT", "EQ")}


@dataclass(frozen=True)
class Step:
    pc: int
    width: int
    ops: tuple[str, ...]
    dest: int | None
    kernel: str | None = None

    def lean(self):
        if self.kernel is not None:
            return f".call {self.kernel} {self.dest}"
        ops = "[" + ",".join(self.ops) + "]"
        if self.dest is None:
            return f".exit {self.width} {ops}"
        return f".go {self.width} {self.dest} {ops}"


@dataclass(frozen=True)
class Chain:
    steps: tuple[Step, ...]
    peak: int

    def lean(self):
        return "(" + " (".join(s.lean() for s in self.steps) + ")" * len(self.steps)


def lift(runtime, pc, arity, reject, kernels, *, fuel=4096):
    """Start at a JUMPDEST with arity unknown words and track literal destinations.

    kernels maps callable PCs to (Lean constant name, arity), not source labels.
    No branch or loop is guessed. A checked arithmetic guard may only jump
    to the same rejection handler as the chain.
    """
    targets = set(generate.jumpdests(runtime))
    if type(reject) is not int or reject not in targets:
        raise ValueError("invalid rejection target")
    if type(arity) is not int or not 0 <= arity <= WIDTH:
        raise ValueError("invalid entry width")
    if type(fuel) is not int or fuel < 1:
        raise ValueError("invalid chain fuel")
    stack = [None] * arity
    seen, steps, peak = set(), [], arity

    def require(size):
        if len(stack) < size:
            raise ValueError(f"stack underflow at pc {pc}")

    while True:
        if type(pc) is not int or pc not in targets:
            raise ValueError(f"invalid jump destination {pc}")
        key = pc, tuple(stack)
        fuel -= 1
        if key in seen or fuel < 0:
            raise ValueError(f"no finite chain at pc {pc}")
        seen.add(key)
        start, width, ops = pc, len(stack), []
        if width > WIDTH:
            raise ValueError(f"stack width {width} at pc {pc}")
        if pc in kernels:
            name, count = kernels[pc]
            if not isinstance(name, str):
                raise ValueError(f"invalid kernel name at pc {pc}")
            lift_kernel._name(name)
            if type(count) is not int or not 0 <= count < width:
                raise ValueError(f"invalid kernel arity at pc {pc}")
            back = stack[-count-1]
            if back not in targets:
                raise ValueError(f"invalid kernel return address at pc {pc}")
            steps.append(Step(start, width, (), back, name))
            stack[-count-1:] = [None]
            pc = back
            continue

        pc += 1
        while True:
            fuel -= 1
            if fuel < 0 or pc >= len(runtime):
                raise ValueError(f"unfinished chain at pc {pc}")
            op = runtime[pc]
            if len(stack) == 1 and runtime.startswith(b"\x90\x56", pc):
                steps.append(Step(start, width, tuple(ops), None))
                return Chain(tuple(steps), peak)
            if op == 0x56:
                require(1)
                target = stack.pop()
                if target not in targets:
                    raise ValueError(f"unresolved jump at pc {pc}")
                steps.append(Step(start, width, tuple(ops), target))
                pc = target
                break
            if len(stack) > WIDTH:
                raise ValueError(f"stack width {len(stack)} at pc {pc}")
            if runtime.startswith(PICK, pc):
                require(3)
                stack[-3:] = [None]
                ops.append(".select")
                pc += len(PICK)
            elif (calc := paths.calculation(runtime, pc)):
                require(2)
                name, target, end = calc
                if target != reject:
                    raise ValueError(f"wrong rejection target at pc {pc}")
                stack[-2:] = [None]
                ops.append(f".bin .{name}")
                pc = end
            elif 0x5f <= op <= 0x7f:
                k = op - 0x5f
                end = pc + 1 + k
                if end > len(runtime):
                    raise ValueError(f"truncated PUSH at pc {pc}")
                x = int.from_bytes(runtime[pc+1:end], "big")
                ops.append(".push 0" if k == 0 else f".literal {k} {x}")
                stack.append(x)
                pc = end
            elif 0x80 <= op <= 0x9f:
                ops.append(lift_emit.shuffle(stack, op, pc))
                pc += 1
            elif op == 0x50:
                require(1)
                stack.pop()
                ops.append(".pop")
                pc += 1
            elif op in PLAIN:
                require(2)
                stack[-2:] = [None]
                ops.append(f".raw .{PLAIN[op]}")
                pc += 1
            else:
                raise ValueError(f"unsupported opcode {op:#x} at pc {pc}")
            peak = max(peak, len(stack))
