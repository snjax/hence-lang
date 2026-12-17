"""Coalesce identical post-CALL continuations before assigning byte offsets.

The dispatch and body checkers re-lift each path from the final bytes. An
entry is eligible only when reached by a return PC, never by fallthrough.
"""
from . import generate


def _blocks(ops, owners):
    for i, label in enumerate(ops):
        if not label.endswith(":") or label[:-1] not in owners:
            continue
        if not i or ops[i-1] != "JUMP" or ops[i+1:i+2] != ["DEST"]:
            continue
        start = i + 2
        end = start
        while end < len(ops) and not ops[end].endswith(":"):
            end += 1
        # Beyond the last byte the EVM fetches STOP. Make both forms
        # comparable without introducing fallthrough in any other block.
        body = ops[start:end]
        if end == len(ops) and body[-3:] == ["0", "0", "TSTORE"]:
            body = body + ["STOP"]
        if body[-4:] == ["0", "0", "TSTORE", "STOP"] or body[-2:] == ["@done", "JUMP"]:
            yield label[:-1], i, end, tuple(body)


def merge(image, groups, *, fallthrough=False):
    """Share whole terminal blocks, optionally entered with a stack adapter.

    Only final calls with state writes are considered. Identical continuations
    reuse the return address for free. An adapter may push the required words
    before another existing entry. When requested, place one such adapter
    directly before its target. Both labels remain valid return destinations.
    The caller prices complete linked images, including any changed widths.
    """
    owners = {f"accepted{i}_{len(group[0][0].following)}": [c.name for c, _ in group]
              for i, group in enumerate(groups) if group[0][0].effect or group[0][0].writes}
    if len(owners) < 2:
        return None
    ops = image.source
    blocks = list(_blocks(ops, owners))
    positions = {label: i for label, i, _, _ in blocks}
    shared, aliases, edits, penalty = {}, {}, {}, {}
    attached = False
    for label, i, end, body in blocks:
        if body in shared:
            aliases["@" + label] = "@" + shared[body]
            edits[i] = end, []
        else:
            shared[body] = label
    for label, i, end, body in sorted(blocks, key=lambda b: len(b[3])):
        if i in edits:
            continue
        # No jump can split a checked operation, address literal or call.
        # Retain only stack shuffles above the existing return destination.
        for offset, op in enumerate(body, 1):
            if not op.startswith(("DUP", "SWAP")):
                break
            target = shared.get(body[offset:])
            if target is None or len(body) - offset <= 5:
                continue
            adapter = [ops[i], "DEST", *body[:offset]]
            at = positions[target]
            if fallthrough and at not in edits:
                # Both entries follow unconditional jumps. Move just the
                # adapter, keeping even an implicit final STOP in place.
                edits[i] = end, []
                edits[at] = at, adapter
                attached = True
                cost = 1  # fall through the shared DEST
            else:
                edits[i] = end, adapter + ["@" + target, "JUMP"]
                cost = 12
            del shared[body]  # never charge a single jump for a chain
            for entry in [label] + [a[1:] for a, b in aliases.items() if b == "@" + label]:
                penalty.update(dict.fromkeys(owners[entry], -cost))
            break
    if not edits or (fallthrough and not attached):
        return None
    result = []
    cursor = 0
    for start, (end, patch) in sorted(edits.items()):
        result.extend(ops[cursor:start])
        result.extend(patch)
        cursor = end
    result.extend(ops[cursor:])
    return generate.Image([aliases.get(op, op) for op in result]), penalty
