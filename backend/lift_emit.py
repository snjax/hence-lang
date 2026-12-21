"""Discover an acyclic event suffix in a linked runtime.

The stack is bottom-first. Known constants guide control flow and expected
memory offsets. The Lean Emit checker re-reads every byte and proves the
offsets, log contents and jumps independently.
"""


def shuffle(stack, op, pc):
    """Apply one DUP or SWAP to a bottom-first stack of optional constants."""
    if 0x80 <= op <= 0x8f:
        n = op - 0x7f
        if len(stack) < n:
            raise ValueError(f"DUP underflow at pc {pc}")
        stack.append(stack[-n])
        return f".dup {n}"
    if not 0x90 <= op <= 0x9f:
        raise ValueError(f"invalid stack operation at pc {pc}")
    n = op - 0x8f
    if len(stack) <= n:
        raise ValueError(f"SWAP underflow at pc {pc}")
    stack[-1], stack[-n-1] = stack[-n-1], stack[-1]
    return f".swap {n}"


def scan(code, pc, stack, *, visited, fuel, terminal, ops, effects, query=False, reject=None,
         calculation=None):
    """Lift a word-returning query or a Flow.emit suffix, including its exit."""
    hints, guarded, used = _path(code, pc, stack, visited, fuel, terminal, ops, effects, query,
                                reject, calculation, 0)
    if guarded:
        return f"(.memory {_memory(hints)})", used
    trace = "[" + ", ".join(hints) + "]"
    return (trace if query else f"(.emit {trace})"), used


def _memory(hints):
    steps = (h if h.startswith((".deny ", ".calc ", ".branch ")) else f".step ({h})" for h in hints)
    return "[" + ", ".join(steps) + "]"


def _has_probe(hints):
    return any(op == ".probe" or isinstance(op, tuple) and _has_probe(op[1]) for op in hints)


def _prefix(hints, *, deferred=False):
    """Split typed guards from a conventional memory-path continuation."""
    # Each pair contains the jump target and the taken arm. The fall-through
    # continues in the parent list. Keep plain memory paths in the old IR.
    # A delayed path may use the first mandatory SSTORE / LOG as its
    # static barrier. The checker validates the opcode and both continuations.
    prefix = next((i for i, op in enumerate(hints) if isinstance(op, tuple) or op == ".probe"
                   or deferred and (op == ".store" or op.startswith((".log ", ".logFrom ")))), None)
    if prefix is not None and hints[prefix] == ".probe":
        tree = f"(.probe {_prefix(hints[prefix+1:])})"
        steps = hints[:prefix]
    elif prefix is not None and isinstance(hints[prefix], str):
        suffix = hints[prefix+1:]
        # A common exit can probe again after an earlier store on a
        # different arm. Keep those probes visible for actual byte replay.
        rest = _prefix(suffix, deferred=True) if _has_probe(suffix) else f"(.continuation {_prefix(suffix)})"
        tree = f"(.effect ({hints[prefix]}) {rest})"
        steps = hints[:prefix]
    elif prefix is not None:
        dest, yes = hints[prefix]
        left = _prefix(hints[prefix+1:], deferred=deferred)
        right = _prefix(yes, deferred=deferred)
        tree = f"(.branch {dest} {left} {right})"
        steps = hints[:prefix]
    elif hints and hints[-1] == ".reason":
        tree = ".reason"
        steps = hints[:-1]
    else:
        return f"(.tail {_memory(hints)})"
    for op in reversed(steps):
        if op.startswith((".deny ", ".calc ")):
            raise ValueError("checked arithmetic before an error guard")
        tree = f"(.step ({op}) {tree})"
    return tree


def reasons(code, pc, *, terminal, ops, effects, reject, calculation, deferred=False):
    hints, _, _ = _path(code, pc, (), set(), 1024, terminal, ops, effects, False,
                        reject, calculation, 0, reasons=True)
    return _prefix(hints, deferred=deferred)


def _path(code, pc, stack, visited, fuel, terminal, ops, effects, query, reject, calculation, size,
          reasons=False):
    stack = list(stack)
    visited = set(visited)
    hints = []
    guarded = False
    used = 0
    while True:
        if used >= fuel or pc in visited or not 0 <= pc < len(code):
            raise ValueError(f"no finite event lift at pc {pc}")
        used += 1
        visited.add(pc)
        if code.startswith(terminal, pc):
            # Match the stack limit in Emit.eval for both terminals.
            if len(stack) > 1022:
                raise ValueError(f"event exit exceeds stack limit at pc {pc}")
            return hints, guarded, used

        op, nxt = code[pc], pc + 1
        if reasons and code.startswith(b"\x5f\x5f\x5d", pc):
            if len(stack) > 1022:
                raise ValueError(f"static probe exceeds stack limit at pc {pc}")
            hint, nxt = ".probe", pc + 3
        elif calculation and not query and (match := calculation(code, pc)):
            if len(stack) < 2:
                raise ValueError(f"underflow at pc {pc}")
            operator, dest, nxt = match
            stack[-2:] = [None]
            guarded = True
            hint = f".calc .{operator} {dest}"
        elif 0x60 <= op <= 0x7f:
            width = op - 0x5f
            nxt += width
            if nxt > len(code):
                raise ValueError(f"truncated PUSH at pc {pc}")
            v = int.from_bytes(code[pc+1:nxt], "big")
            stack.append(v)
            hint = f".next (.push {width} {v})"
        elif 0x80 <= op <= 0x9f:
            hint = shuffle(stack, op, pc)
        elif op == 0x57 and reject and not query:
            if len(stack) < 2 or stack[-1] is None:
                raise ValueError(f"nonconstant branch or underflow at pc {pc}")
            guarded = True
            dest = stack[-1]
            del stack[-2:]
            if not 0 <= dest < len(code) or code[dest] != 0x5b:
                raise ValueError(f"invalid branch at pc {pc}")
            if code.startswith(reject, dest):
                hint = f".deny {dest}"
            else:
                # Each successor inherits the same memory, stack and ancestors.
                # Charge the whole tree, including each copy of a shared tail.
                yes, _, cost = _path(code, dest, stack, visited, fuel - used, terminal, ops,
                                     effects, query, reject, calculation, size, reasons)
                used += cost
                hint = (dest, yes) if reasons else f".branch {dest} {_memory(yes)}"
        elif op == 0xfd and reasons:
            if len(stack) < 2:
                raise ValueError(f"underflow at pc {pc}")
            return hints + [".reason"], True, used
        elif op == 0x56:
            if not stack or stack[-1] is None:
                raise ValueError(f"nonconstant jump or underflow at pc {pc}")
            nxt = stack.pop()
            if not 0 <= nxt < len(code) or code[nxt] != 0x5b:
                raise ValueError(f"invalid jump at pc {pc}")
            hint = f".go {nxt}"
        elif op == 0x59:
            # The append-only emitter tracks full words. Lean reconstructs
            # this length independently from the executed memory operations.
            stack.append(size)
            hint = ".msize"
        elif op == 0x20:
            if size != 64 or stack[-2:] != [64, 0]:
                raise ValueError(f"expected KECCAK over two words at pc {pc}")
            stack[-2:] = [None]
            hint = ".hashPair"
        elif op == 0x19:
            if not stack:
                raise ValueError(f"underflow at pc {pc}")
            stack[-1] = None
            hint = ".inv"
        elif op in (0x17, 0x1b):
            if len(stack) < 2:
                raise ValueError(f"underflow at pc {pc}")
            stack[-2:] = [None]
            hint = ".bor" if op == 0x17 else ".shl"
        elif op == 0x52:
            if len(stack) < 2 or stack[-1] != size:
                raise ValueError(f"expected MSTORE at offset {size} at pc {pc}")
            del stack[-2:]
            size += 32
            hint = ".mstore"
        elif 0xa0 <= op <= 0xa4:
            k = op - 0xa0
            off = stack[-1] if stack else None
            if (len(stack) < 2 + k or off is None or off % 32 or off > size
                    or stack[-2] != size - off):
                raise ValueError(f"expected LOG{k} over whole words ending at {size} at pc {pc}")
            del stack[-(2+k):]
            hint = f".logFrom {k} {off // 32}" if off else f".log {k}"
        elif op in ops or op in effects:
            name, pop, push = (ops if op in ops else effects)[op]
            if len(stack) < pop:
                raise ValueError(f"underflow at pc {pc}")
            del stack[len(stack)-pop:]
            stack.extend([0 if op == 0x5f else None] * push)
            hint = f".next {name}" if op in ops else f".{name}"
        else:
            raise ValueError(f"unsupported event opcode {op:#x} at pc {pc}")
        if len(stack) > 1024:
            raise ValueError(f"stack overflow at pc {pc}")
        hints.append(hint)
        pc = nxt
