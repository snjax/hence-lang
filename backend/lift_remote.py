"""Untrusted hints for FrameProof.Remote, recovered solely from linked bytes."""

if __package__:
    from . import lift, lift_emit, lift_ack
else:
    import lift, lift_emit, lift_ack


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


def trace(code, start, *, effects=False, fuel=512, mixed=False):
    """Compute only control-flow hints. Lean checks all memory, stack and
    ABI equations against the DSL requests and both actual branch outcomes.
    Re-entering an internal helper with a different return label is allowed.
    """
    if mixed and not effects:
        raise ValueError("mutable ABI policy requires a guarded entry")
    left = fuel

    def walk(pc, stack, visited):
        nonlocal left
        left -= 1
        key = pc, stack
        if left < 0 or key in visited or not 0 <= pc < len(code) or len(stack) > 1024:
            raise ValueError(f"no finite remote lift at pc {pc}")
        seen = visited | {key}
        if effects and code.startswith(lift.RELEASE, pc):
            return ".done"
        if code.startswith(lift.REJECT, pc):
            return ".revert"
        op, nxt = code[pc], pc + 1
        if not effects and op == 0xf3 and stack[-2:] == (32, 0):
            return ".reply"
        if op == 0x5a:
            if mixed and code.startswith(b"\x5a\xf1", pc):
                ack = lift_ack.recover(code, pc, stack)
                recur = walk(ack.ret, stack[:-ack.popped], seen)
                return f"(.move {ack.mode} {ack.reject} {ack.ret} {recur})"
            bad, ret = strict_call(code, pc, stack)
            return f"(.invoke {bad} {ret} {walk(ret, stack[:-6] + (None,), seen)})"
        if op == 0x30:
            return f"(.self {walk(nxt, stack + (None,), seen)})"
        if op == 0x51 and not mixed:
            if not stack or stack[-1] is not None and stack[-1] % 32:
                raise ValueError(f"expected aligned MLOAD at pc {pc}")
            return f"(.mload {walk(nxt, stack[:-1] + (None,), seen)})"
        if op == 0x52:
            if len(stack) < 2 or stack[-1] is not None and stack[-1] % 32:
                raise ValueError(f"expected aligned MSTORE at pc {pc}")
            if stack[-1] is None:
                if mixed:
                    raise ValueError(f"dynamic MSTORE in mixed trace at pc {pc}")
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

    if effects:
        if not code.startswith(lift.ACQUIRE, start):
            raise ValueError("expected transient acquire")
        start += len(lift.ACQUIRE)
    return walk(start, (), frozenset())


def module(namespace, code, starts, *, mixed=False, fuel=512):
    profile = "Remote.Sequence" if mixed else "Remote"
    hints = "\n\n".join(
        f"def {name} : IR.Auto.FrameProof.{profile}.Trace :=\n  {trace(code, start, effects=effects, mixed=mixed, fuel=fuel)}"
        for name, (start, effects) in starts.items())
    return f"""-- Untrusted trace hints generated by backend/lift_remote.py.
import FormalEVM.IR.Auto.{profile}.Trace

namespace {namespace}
set_option maxRecDepth 64000

{hints}

end {namespace}
"""
