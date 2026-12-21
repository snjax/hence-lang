"""Untrusted discovery of small acyclic EVM traces from *linked* bytecode.

Only data, never the storage projection or a theorem, comes from this pass.
Lean independently decodes the indicated regions and checks stack, jumps, gas
and both outgoing edges of each conditional. All PC guesses are expendable.
"""

if __package__:
    from . import checked, generate, lift_emit
else:
    import checked, generate, lift_emit

RETURN_WORD = bytes.fromhex("5f5260205ff3")
SIZED_RETURN = bytes.fromhex("5f52595ff3")
REJECT = bytes.fromhex("5b5f5ffd")
# operation, number of inputs, number of outputs
OPS = {
    0x01: ("(.binary .add)", 2, 1), 0x03: ("(.binary .sub)", 2, 1),
    0x04: ("(.binary .div)", 2, 1), 0x10: ("(.binary .lt)", 2, 1),
    0x11: ("(.binary .gt)", 2, 1), 0x14: ("(.binary .eq)", 2, 1),
    0x1c: (".shr", 2, 1),
    0x15: (".iszero", 1, 1), 0x33: (".caller", 0, 1), 0x34: (".value", 0, 1),
    0x35: (".input", 1, 1), 0x36: (".size", 0, 1), 0x50: (".pop", 1, 0),
    0x54: (".load", 1, 1), 0x5b: (".label", 0, 0), 0x5f: (".zero", 0, 1),
}


ACQUIRE = bytes.fromhex("60015f5d")
LOCAL = bytes.fromhex("5f5f5d")
ACK = bytes.fromhex("60015f5260205ff3")
STOP = b"\x00"
RELEASE = bytes.fromhex("5f5f5d00")
EFFECTS = {0x55: ("store", 2, 0), 0x42: ("clock", 0, 1), 0x18: ("xor", 2, 1)}


# Same instruction vocabulary as the scheduler. The Lean checker re-reads
# every opcode, the conditional destination and the entire rejection path.
ARITHMETIC = tuple((key[:-1].lower(), bytes(generate.OPS[x] for x in asm.split()))
                   for key, asm in checked.GUARDS.items() if key.endswith("!"))


def calculation(code, pc):
    for name, guard in ARITHMETIC:
        if not code.startswith(guard, pc):
            continue
        at = pc + len(guard)
        if at >= len(code) or code[at] not in (0x5f, 0x60, 0x61):
            continue
        width = code[at] - 0x5f
        end = at + 1 + width
        dest = int.from_bytes(code[at+1:end], 'big')
        if (end < len(code) and code[end] == 0x57 and code.startswith(REJECT, dest)
                and width == (dest.bit_length() + 7) // 8):
            return name, dest, end + 1


def _direct_write(code, pc):
    """Require a straight-line write prefix. Lean rechecks Flow.forcesWrite."""
    while 0 <= pc < len(code):
        op = code[pc]
        if op == 0x55 or 0xa0 <= op <= 0xa4:
            return True
        if 0x60 <= op <= 0x7f:
            pc += op - 0x5f
        elif (op not in OPS and op not in EFFECTS and not 0x80 <= op <= 0x9f
              and op not in (0x17, 0x1b, 0x20, 0x52, 0x59)):
            return False
        pc += 1
    return False


def trace(code, start, *, fuel=256, effects=False, query=False, kernels=None, arithmetic=False,
          memory_arithmetic=False):
    """Follow constant jumps, including chained return addresses on stack.

    In a World action or query, kernels maps an entry PC to (Lean name, arity).
    This is a cut point, not an allowlist. Lean requires a proof of the entire
    body and checks the stack, concrete linked image and actual return address.
    memory_arithmetic opts into folding checked blocks after the first MSTORE,
    independently of arithmetic, to keep older linked traces reproducible.
    """
    if arithmetic and not (effects or query):
        raise ValueError("checked rollback requires a World action or query")
    if memory_arithmetic and not effects:
        raise ValueError("checked memory rollback requires a World action")
    if effects and query:
        raise ValueError("a query cannot acquire the transient lock")
    if kernels and not (effects or query):
        raise ValueError("World context required for subroutines")
    # All action entries fault in static context. Only a nonzero
    # transient acquisition requires release before STOP or RETURN.
    # Lean derives the permitted exit independently from the ABI header.
    terminal = (RELEASE, LOCAL + ACK)
    if effects:
        if code.startswith(LOCAL, start):
            start += len(LOCAL)
            terminal = (STOP, ACK)
        elif code.startswith(ACQUIRE, start):
            start += len(ACQUIRE)
        elif _direct_write(code, start):
            terminal = (STOP, ACK)
        else:
            raise ValueError("expected transient acquire, static guard or direct write")
    left = fuel

    def walk(pc, stack, visited):
        nonlocal left
        left -= 1
        key = (pc, stack) if kernels else pc
        if left < 0 or key in visited or not 0 <= pc < len(code):
            raise ValueError(f"no finite lift at pc {pc}")
        seen = visited | {key}
        if kernels and pc in kernels:
            name, arity = kernels[pc]
            if arity < 0 or len(stack) <= arity:
                raise ValueError(f"invalid subroutine frame at pc {pc}")
            ret = stack[-1-arity]
            if ret is None or not 0 <= ret < len(code) or code[ret] != 0x5b:
                raise ValueError(f"invalid subroutine return at pc {pc}")
            out = stack[:-1-arity] + (None,)
            return f"(.invoke {name} {ret} {walk(ret, out, seen)})"
        if effects and code.startswith(terminal, pc):
            return ".done"
        if not effects and code.startswith((RETURN_WORD, SIZED_RETURN), pc):
            return ".word"
        if code.startswith(REJECT, pc):
            return ".revert"
        op = code[pc]
        if arithmetic and (match := calculation(code, pc)):
            if len(stack) < 2:
                raise ValueError(f"underflow at pc {pc}")
            operator, dest, nxt = match
            return f"(.calc .{operator} {dest} {walk(nxt, stack[:-2] + (None,), seen)})"
        if (effects or query) and 0x80 <= op <= 0x9f:
            out = list(stack)
            hint = lift_emit.shuffle(out, op, pc)
            step = f".pre ({hint})" if effects else hint
            return f"({step} {walk(pc + 1, tuple(out), seen)})"
        if effects and (op in (0x52, 0x59) or 0xa0 <= op <= 0xa4):
            hint, used = lift_emit.scan(code, pc, stack, visited=() if kernels else visited, fuel=left + 1,
                                        terminal=terminal, ops=OPS, effects=EFFECTS, reject=REJECT,
                                        calculation=calculation if memory_arithmetic else None)
            left -= used - 1
            return hint
        if 0x60 <= op <= 0x7f:
            width = op - 0x5f
            nxt = pc + 1 + width
            if nxt > len(code):
                raise ValueError(f"truncated PUSH at pc {pc}")
            v = int.from_bytes(code[pc+1:nxt], "big")
            name, out = f"(.push {width} {v})", stack + (v,)
        elif op in (0x56, 0x57):
            if len(stack) < op - 0x55 or stack[-1] is None:
                raise ValueError(f"nonconstant jump or underflow at pc {pc}")
            dest = stack[-1]
            if op == 0x56:
                return f"(.go {dest} {walk(dest, stack[:-1], seen)})"
            no = walk(pc + 1, stack[:-2], seen)
            yes = walk(dest, stack[:-2], seen)
            return f"(.branch {dest} {no} {yes})"
        elif query and op == 0x1c:
            if len(stack) < 2:
                raise ValueError(f"underflow at pc {pc}")
            return f"(.shr {walk(pc + 1, stack[:-2] + (None,), seen)})"
        elif (effects and op in EFFECTS) or (query and op == 0x42):
            name, pop, push = EFFECTS[op]
            if len(stack) < pop:
                raise ValueError(f"underflow at pc {pc}")
            out = stack[:len(stack)-pop] + (None,) * push
            return f"(.{name} {walk(pc + 1, out, seen)})"
        elif op == 0x80:
            if not stack:
                raise ValueError(f"underflow at pc {pc}")
            name, nxt, out = ".dupTop", pc + 1, stack + (stack[-1],)
        elif op in OPS:
            name, pop, push = OPS[op]
            if len(stack) < pop:
                raise ValueError(f"underflow at pc {pc}")
            out = stack[:len(stack)-pop] + ((0 if op == 0x5f else None),) * push
            nxt = pc + 1
        else:
            raise ValueError(f"unsupported opcode {op:#x} at pc {pc}")
        return f"(.next {name} {walk(nxt, out, seen)})"

    return walk(start, (), frozenset())


def module(namespace, code, starts):
    paths = ",\n   ".join(trace(code, pc) for pc in starts)
    return f"""-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import Hence.IR.Auto.Trace

namespace {namespace}
open IR.Auto.WP

def reads : List Trace :=
  [{paths}]

end {namespace}
"""


def effects_module(namespace, code, starts, *, name="writes"):
    paths = ",\n   ".join(trace(code, pc, effects=True) for pc in starts)
    return f"""-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import Hence.IR.Auto.Flow

namespace {namespace}
open IR.Auto.FrameProof

def {name} : List Flow :=
  [{paths}]

end {namespace}
"""


def read_memory(code, start):
    """Lift a linear memory query ending in a one-word ABI reply."""
    return lift_emit.scan(code, start, (), visited=set(), fuel=256, terminal=RETURN_WORD,
                          ops=OPS, effects={}, query=True)[0]


def width_tests(code, start):
    """Decode independent SHR/JUMPI tests or a pair sharing one branch."""
    pc, tests = start, []
    while True:
        raw = code[pc:pc + 13]
        if raw[:1]+raw[2:4]+raw[5:8]+raw[9:11]+raw[12:13] == bytes.fromhex("6035603517601c6057"):
            tests.append(f"⟨.pair {raw[1]} {raw[4]},{raw[8]}⟩")
            pc += 13
        elif raw[:1]+raw[2:4]+raw[5:7]+raw[8:9] == bytes.fromhex("6035601c6057"):
            tests.append(f"⟨{raw[1]},{raw[4]}⟩")
            pc += 9
        else:
            return tests, pc


def guarded(code, start, *, arithmetic=False, memory_arithmetic=False):
    """Read fixed-width calldata checks before the action body.

    Both the jump targets and equivalence with the contract's own ABI are
    checked independently by WidthGuard.link.
    """
    tests, pc = width_tests(code, start)
    path = trace(code, pc, effects=True, arithmetic=arithmetic, memory_arithmetic=memory_arithmetic)
    return f"⟨[{','.join(tests)}], {path}⟩"


def guarded_reason(code, start, *, delayed=False):
    """Read width checks, a local guard tree and its memory continuation."""
    tests, pc = width_tests(code, start)
    if delayed:
        terminal = (STOP, ACK)
    elif code.startswith(LOCAL, pc):
        pc += len(LOCAL)
        terminal = (STOP, ACK)
    elif code.startswith(ACQUIRE, pc):
        pc += len(ACQUIRE)
        terminal = (RELEASE, LOCAL + ACK)
    else:
        raise ValueError("expected transient acquire or static guard")
    path = lift_emit.reasons(code, pc, terminal=terminal, ops=OPS, effects=EFFECTS,
                             reject=REJECT, calculation=calculation, deferred=delayed)
    return f"⟨[{','.join(tests)}], {path}⟩"


def guarded_module(namespace, code, starts, *, name, arithmetic=False, memory_arithmetic=False):
    paths = ",\n   ".join(guarded(code, pc, arithmetic=arithmetic, memory_arithmetic=memory_arithmetic)
                           for pc in starts)
    return f"""-- Untrusted trace hints, generated from runtime bytes by backend/lift.py.
import Hence.IR.Auto.Narrow

namespace {namespace}
open IR.Auto.FrameProof.WidthGuard

def {name} : List Trace :=
  [{paths}]

end {namespace}
"""
