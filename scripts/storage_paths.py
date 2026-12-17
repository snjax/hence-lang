"""Lift local methods to Storage.Plain blocks for stitch_storage.

The inferred stack and memory shapes are proposals. A bad shape leaves
an unsolved goal at the corresponding edge in Lean. No annotations from
the assembler are needed between an ABI entry and its shared continuations.
"""
from collections import deque

from segments import SHAPES, boundaries


def discover(code, entries, exits, *, prefix="plain", budget=4096):
    """Walk static jumps, splitting at storage effects and control flow.

    Track only stack height, local literals, and the number of initialized
    memory words. Values at block boundaries are new quantified variables,
    including at joins. MSTORE must use a known, aligned offset. Dynamic
    jumps or effectful calls require a separate rule and explicit cut.
    """
    pcs = list(boundaries(code))
    after = dict(zip(pcs, pcs[1:]))
    if pcs[-1] != len(code):
        raise ValueError("truncated PUSH")
    stops = set(exits)
    queue = deque((pc, 0, 0) for pc in entries)
    if not queue or not (stops | {x[0] for x in queue}) <= after.keys():
        raise ValueError("expected instruction boundaries")
    seen, blocks = set(), []
    while queue:
        start, height, words = queue.popleft()
        shape = start, height, words
        if start in stops or shape in seen:
            continue
        seen.add(shape)
        stack = [None] * height
        pc, mem = start, words
        while True:
            budget -= 1
            if budget < 0:
                raise ValueError("path discovery budget exceeded")
            if pc in stops:
                break
            if pc not in after:
                raise ValueError("fallthrough outside runtime")
            op, end = code[pc], after[pc]
            if op in (0, 0xf3, 0xfd):
                break
            if op in (0x54, 0x55):
                need = 1 if op == 0x54 else 2
                if len(stack) < need:
                    raise ValueError(f"storage underflow at {pc}")
                queue.append((end, len(stack) - (0 if op == 0x54 else 2), mem))
                break
            if op in (0x56, 0x57):
                need = 1 if op == 0x56 else 2
                if len(stack) < need or stack[-1] is None:
                    raise ValueError(f"unresolved branch at {pc}")
                dest = stack[-1]
                if dest not in after or code[dest] != 0x5b:
                    raise ValueError(f"invalid destination at {pc}")
                queue.append((dest, len(stack)-need, mem))
                if op == 0x57:
                    queue.append((end, len(stack)-need, mem))
                pc = end
                break
            if 0x5f <= op <= 0x7f:
                stack.append(int.from_bytes(code[pc+1:end], "big"))
            elif op == 0x52:
                if len(stack) < 2 or stack[-1] is None or stack[-1] % 32 or stack[-1] > 32*mem:
                    raise ValueError(f"unsupported memory write at {pc}")
                mem = max(mem, stack[-1] // 32 + 1)
                del stack[-2:]
            elif op in SHAPES:
                need, result, _ = SHAPES[op]
                if len(stack) < need:
                    raise ValueError(f"stack underflow at {pc}")
                if 0x80 <= op <= 0x8f:
                    stack.append(stack[-need])
                elif 0x90 <= op <= 0x9f:
                    stack[-1], stack[-need] = stack[-need], stack[-1]
                else:
                    stack[len(stack)-need:] = [None] * len(result)
            else:
                raise ValueError(f"unsupported opcode {op:#x} at {pc}")
            if len(stack) > 1024:
                raise ValueError(f"stack overflow at {pc}")
            pc = end
        if pc > start:
            # Unary names match segment's single-token alpha binders.
            args = " ".join("v" + "x"*n for n in range(height))
            memory = ["w" + "x"*n for n in range(words)]
            blocks.append((f"{prefix}{start}_{height}_{words}", start, pc, args, memory))
    return sorted(blocks, key=lambda row: row[1:3])
