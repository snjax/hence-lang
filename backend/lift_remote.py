"""Untrusted hints for FrameProof.Remote, recovered solely from linked bytes."""

if __package__:
    from . import lift, lift_emit, lift_ack
else:
    import lift, lift_emit, lift_ack


def direct_call(code, pc, stack):
    """Inline success is the conjunction of status and exact ABI length."""
    short = code.startswith(bytes.fromhex("5afa3d59"), pc)
    span, marker = (10, "59") if short else (11, "6020")
    body = code[pc:pc + span]
    if len(body) != span or len(stack) < 5:
        raise ValueError(f"truncated direct STATICCALL at pc {pc}")
    bad = body[-2]
    if body != bytes.fromhex(f"5afa3d{marker}14161560{bad:02x}57") or not code.startswith(lift.REJECT, bad):
        raise ValueError(f"expected strict word after direct STATICCALL at pc {pc}")
    out_size, out_off, size, off, _ = stack[-5:]
    if ((off, out_off) != (28, 0) or out_size not in (None, 32)
            or size is None or size % 32 != 4):
        raise ValueError(f"expected ABI window at pc {pc}")
    return bad, short, pc + span


def strict_call(code, pc, stack):
    """Match GAS STATICCALL + strict word decoding. Stack is bottom first."""
    body = code[pc:pc + 17]
    if len(body) != 17:
        raise ValueError(f"truncated STATICCALL helper at pc {pc}")
    bad = body[4]
    if body != bytes.fromhex(f"5afa1560{bad:02x}573d60201860{bad:02x}575f519056"):
        raise ValueError(f"expected strict word after STATICCALL at pc {pc}")
    if not code.startswith(lift.REJECT, bad):
        raise ValueError(f"invalid refusal at pc {pc}")
    if len(stack) < 6:
        raise ValueError(f"STATICCALL underflow at pc {pc}")
    ret, out_size, out_off, size, off, _ = stack[-6:]
    if (off, out_off, out_size) != (28, 0, 32) or size is None or size % 32 != 4:
        raise ValueError(f"expected ABI window at pc {pc}")
    if ret is None or not 0 <= ret < len(code) or code[ret] != 0x5b:
        raise ValueError(f"invalid return at pc {pc}")
    return bad, ret


def trace(code, start, *, effects=False, fuel=512, mixed=False, kernels=None, arithmetic=False, published=False):
    """Compute only control-flow hints. Lean checks all memory, stack and
    ABI equations against the DSL requests and both actual branch outcomes.
    As in lift.trace, kernels maps byte locations to (Lean name, arity).
    Checked arithmetic must be requested separately from raw MUL and SHL.
    Re-entering an internal helper with a different return label is allowed.
    """
    if mixed and not effects:
        raise ValueError("mutable ABI policy requires a guarded entry")
    left = fuel

    def visit(pc, stack, visited, extent):
        nonlocal left

        def walk(dest, words, seen):
            return visit(dest, words, seen, extent)

        left -= 1
        key = pc, stack
        if left < 0 or key in visited or not 0 <= pc < len(code) or len(stack) > 1024:
            raise ValueError(f"no finite remote lift at pc {pc}")
        seen = visited | {key}
        if kernels and pc in kernels:
            name, arity = kernels[pc]
            if not all(part.isidentifier() for part in name.split(".")):
                raise ValueError(f"invalid kernel name at pc {pc}")
            if arity < 0 or len(stack) <= arity:
                raise ValueError(f"invalid subroutine frame at pc {pc}")
            ret = stack[-1-arity]
            if ret is None or not 0 <= ret < len(code) or code[ret] != 0x5b:
                raise ValueError(f"invalid subroutine return at pc {pc}")
            extent = None
            out = stack[:-1-arity] + (None,)
            return f"(.kernel {name} {ret} {walk(ret, out, seen)})"
        if published and code[pc] == 0:
            return ".done"
        if effects and mixed and code.startswith(lift.RELEASE[:-1] + b"\xf3", pc):
            return ".reply"
        if effects and (code.startswith(lift.RELEASE, pc) or code[pc:] == lift.RELEASE[:-1]):
            return ".done"
        if code.startswith(lift.REJECT, pc):
            return ".revert"
        op, nxt = code[pc], pc + 1
        if op == 0x59:
            # Infer a static .word index for the offset only. The checker
            # proves MSIZE from actual memory, including across requests.
            offset = extent if code[nxt:nxt+1] == b"\x52" else None
            return f"(.msize {walk(nxt, stack + (offset,), seen)})"
        if not effects and op == 0xf3 and (stack[-2:] == (32, 0) or
                                          not mixed and stack[-2:] == (None, 0)):
            return ".reply"
        if mixed and op == 0xfd:
            if len(stack) < 2:
                raise ValueError(f"REVERT underflow at pc {pc}")
            return ".reason"
        if mixed and 0xa0 <= op <= 0xa4:
            extent = None
            count = op - 0xa0
            if len(stack) < count + 2:
                raise ValueError(f"LOG underflow at pc {pc}")
            return f"(.log {count} {walk(nxt, stack[:-2-count], seen)})"
        if arithmetic and (match := lift.calculation(code, pc)):
            if len(stack) < 2:
                raise ValueError(f"arithmetic underflow at pc {pc}")
            name, dest, nxt = match
            return f"(.calc .{name} {dest} {walk(nxt, stack[:-2] + (None,), seen)})"
        if op == 0x20:
            if extent != 64 or stack[-2:] != (64, 0):
                raise ValueError(f"expected KECCAK over two words at pc {pc}")
            return f"(.op .hashPair {walk(nxt, stack[:-2] + (None,), seen)})"
        if op in (0x17, 0x19):
            pop, hint = (2, "bor") if op == 0x17 else (1, "inv")
            if len(stack) < pop:
                raise ValueError(f"underflow at pc {pc}")
            return f"(.op .{hint} {walk(nxt, stack[:-pop] + (None,), seen)})"
        if op in (0x02, 0x1b, 0x1c):
            if len(stack) < 2:
                raise ValueError(f"arithmetic underflow at pc {pc}")
            name = {0x02: "mul", 0x1b: "shl", 0x1c: "shr"}[op]
            return f"(.{name} {walk(nxt, stack[:-2] + (None,), seen)})"
        if op == 0x5a:
            # All recognised requests use [28, 28+4+32*n) and return
            # into word zero. Larger requests can expand memory as well.
            call = code.startswith(b"\x5a\xf1", pc)
            size = 4 if call else 3
            if extent is not None and len(stack) >= size and stack[-size] is not None:
                extent = max(extent, 28 + stack[-size])
            if mixed and call:
                ack = lift_ack.recover(code, pc, stack)
                recur = walk(ack.ret, stack[:-ack.popped], seen)
                return f"(.move {ack.mode} {ack.reject} {ack.ret} {recur})"
            if code.startswith(b"\x5a\xfa\x3d", pc):
                bad, short, nxt = direct_call(code, pc, stack)
                if mixed:
                    if short:
                        raise ValueError(f"expected explicit word size after mixed STATICCALL at pc {pc}")
                    return f"(.direct {bad} {walk(nxt, stack[:-5], seen)})"
                return f"(.direct {bad} {str(short).lower()} {walk(nxt, stack[:-5], seen)})"
            bad, ret = strict_call(code, pc, stack)
            return f"(.invoke {bad} {ret} {walk(ret, stack[:-6] + (None,), seen)})"
        if op == 0x30:
            return f"(.self {walk(nxt, stack + (None,), seen)})"
        if op in (0x51, 0x52) and stack and extent is not None:
            extent = None if stack[-1] is None else max(extent, stack[-1] + 32)
        if op == 0x51:
            if not stack or stack[-1] is not None and stack[-1] % 32:
                raise ValueError(f"expected aligned MLOAD at pc {pc}")
            return f"(.mload {walk(nxt, stack[:-1] + (None,), seen)})"
        if op == 0x52:
            if len(stack) < 2 or stack[-1] is not None and stack[-1] % 32:
                raise ValueError(f"expected aligned MSTORE at pc {pc}")
            if stack[-1] is None:
                return f"(.mstore {walk(nxt, stack[:-2], seen)})"
            return f"(.word {stack[-1] // 32} {walk(nxt, stack[:-2], seen)})"
        if 0x80 <= op <= 0x9f:
            out = list(stack)
            hint = f"({lift_emit.shuffle(out, op, pc)})"
        elif 0x60 <= op <= 0x7f:
            width = op - 0x5f
            nxt += width
            if nxt > len(code):
                raise ValueError(f"truncated PUSH at pc {pc}")
            v = int.from_bytes(code[pc+1:nxt], "big")
            hint, out = f"(.next (.push {width} {v}))", stack + (v,)
        elif op in (0x56, 0x57):
            if len(stack) < op - 0x55 or stack[-1] is None:
                raise ValueError(f"nonconstant jump or underflow at pc {pc}")
            dest = stack[-1]
            if not 0 <= dest < len(code) or code[dest] != 0x5b:
                raise ValueError(f"invalid jump at pc {pc}")
            if op == 0x57:
                no = walk(nxt, stack[:-2], seen)
                yes = walk(dest, stack[:-2], seen)
                return f"(.branch {dest} {no} {yes})"
            hint, out, nxt = f"(.go {dest})", stack[:-1], dest
        elif op in lift.OPS or (op in lift.EFFECTS and (effects or op != 0x55)):
            name, pop, push = (lift.OPS if op in lift.OPS else lift.EFFECTS)[op]
            if len(stack) < pop:
                raise ValueError(f"underflow at pc {pc}")
            out = stack[:len(stack)-pop] + (0 if op == 0x5f else None,) * push
            hint = f"(.next {name})" if op in lift.OPS else f".{name}"
        else:
            raise ValueError(f"unsupported remote opcode {op:#x} at pc {pc}")
        return f"(.op {hint} {walk(nxt, tuple(out), seen)})"

    if effects and not published:
        if not code.startswith(lift.ACQUIRE, start):
            raise ValueError("expected transient acquire")
        start += len(lift.ACQUIRE)
    return visit(start, (), frozenset(), 0)


def module(namespace, code, starts, *, mixed=False, fuel=512, kernels=None, arithmetic=False):
    profile = "Remote.Sequence" if mixed else "Remote"
    options = dict(mixed=mixed, fuel=fuel, kernels=kernels, arithmetic=arithmetic)
    hints = "\n\n".join(
        f"def {name} : IR.Auto.FrameProof.{profile}.Trace :=\n  {trace(code, start, effects=effects, **options)}"
        for name, (start, effects) in starts.items())
    return f"""-- Untrusted trace hints generated by backend/lift_remote.py.
import FormalEVM.IR.Auto.{profile}.Trace

namespace {namespace}
set_option maxRecDepth 64000

{hints}

end {namespace}
"""
