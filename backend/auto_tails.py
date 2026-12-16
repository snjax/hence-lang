"""Share repeated write suffixes of compact, already linked Auto handlers.

This pass runs on a proposal only. The real deployment and all calls compete
with the unchanged image, and each arm is still replayed independently.
"""
from dataclasses import replace


def _scan(code):
    """Decode once, including immediates. All existing edges must be static."""
    pc, previous = 0, None
    after, links = {}, {}
    while pc < len(code):
        op = code[pc]
        if op == 0x57:
            if previous is None or code[previous] not in (0x60, 0x61):
                return None
            links[previous] = int.from_bytes(code[previous+1:pc], "big")
        elif op in (0x38, 0x39, 0x56, 0x58):
            # CODESIZE, CODECOPY, JUMP and PC need separate relocation rules.
            return None
        previous, pc = pc, pc + 1 + (op-0x5f if 0x60 <= op <= 0x7f else 0)
        after[previous] = pc
    if pc != len(code) or any(dst not in after or code[dst] != 0x5b for dst in links.values()):
        return None
    return after, links


def _cuts(code, after, start):
    # Cut only between guards and before writes. The proof generator
    # still sees intact ABI screens, arithmetic checks and result encoders.
    cuts, write = [], False
    pc = start
    while pc in after:
        op = code[pc]
        if op == 0x5b:
            return  # split handler or unrecognised fallthrough
        if op == 0x55:
            write = True
        pc = after[pc]
        if op == 0x57 and not write:
            cuts.append(pc)
        if op in (0, 0xf3, 0xfd):
            if write:
                for cut in cuts:
                    if pc - cut >= 5:
                        yield cut, pc
            return


def merge(image, methods):
    """Choose the largest saving from one group. Use only forward jumps."""
    code = image.runtime
    if image.mode not in ("grouped", "fused", "local", "compact") or len(code) > 256:
        return image
    decoded = _scan(code)
    if decoded is None:
        return image
    after, links = decoded
    groups = {}
    for start, method in zip(image.starts, methods, strict=True):
        pc = start + 9*sum(ty != 'uint' for ty in method['inputs'])
        for cut, end in _cuts(code, after, pc):
            groups.setdefault(code[cut:end], set()).add(cut)
    if not groups:
        return image

    def saving(fragment):
        # PUSH1 dest JUMP per replaced suffix, plus one shared JUMPDEST.
        return (len(fragment)-3)*(len(groups[fragment])-1) - 1

    fragment = max(groups, key=saving)
    if saving(fragment) <= 0:
        return image
    *sources, target = sorted(groups[fragment])
    size = len(fragment)

    def relocate(pc):
        return pc - (size-3)*sum(at < pc for at in sources) + int(pc > target)

    protected = [*image.entries, *image.starts, *links.values()]
    if any(at < pc < at + size for pc in protected for at in sources):
        return image
    out = bytearray()
    pc = 0
    while pc < len(code):
        if pc in sources:
            out.extend((0x60, relocate(target), 0x56))
            pc += size
            continue
        if pc == target:
            out.append(0x5b)
        end = after[pc]
        if pc in links:
            out.append(code[pc])
            out.extend(relocate(links[pc]).to_bytes(end-pc-1, "big"))
        else:
            out.extend(code[pc:end])
        pc = end
    assert len(out) == len(code) - saving(fragment)
    return replace(image, runtime=bytes(out), entries=list(map(relocate, image.entries)),
                   starts=list(map(relocate, image.starts)))
