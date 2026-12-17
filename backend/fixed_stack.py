"""Reinvest shorter address and pair-key paths in a fallthrough event return.

Only rewrite complete instruction windows inside local methods. The caller links
both schedules and prices the actual constructor. Byte replay rediscovers the
windows without an optimization profile and lifts each selected instruction.
"""
from . import fixed, generate


def hint(code):
    """Fast replay hint. A hit in a literal never skips a full byte comparison."""
    return any(bytes.fromhex(seq) in code for seq in (
        "6004358060", "59525960243580595f20", "5952596020604435595f20"))


def schedule(image, names, getters, joins, *, private_return=True):
    """Propose a faster schedule for the same method graph, or no change."""
    source = image.source.copy()
    starts = {token: i+1 for i, token in enumerate(source) if token.endswith(".body:")}
    # Each eligible body begins with empty memory. Branches and the event
    # suffix retain exactly the same input stack. No edge enters a window.
    edits = []
    for r in getters.ordinary.rows:
        if not isinstance(r, fixed.Getter) or r.count is None or r.count < 256 or r.count & (r.count-1):
            continue
        start = starts[names[r.name] + ".body:"]
        guard = f"{r.count.bit_length()-1} SHR @reject JUMPI"
        before = f"4 LOAD {guard} 4 LOAD".split()
        if source[start:start+len(before)] == before:
            edits.append((start, len(before), f"4 LOAD DUP1 {guard}".split()))

    inline = []
    label = None
    for name, move in (joins or {}).items():
        start = starts[names[name] + ".body:"]
        if move.joint and not move.zero:
            # Delegated debit. Hash the pair before loading the amount.
            # Keep the size of the two-word scratch area as the log offset.
            before = "36 LOAD 4 LOAD 64 32 68 LOAD DUP4 0 STORE CALLER MSIZE STORE MSIZE 0 KECCAK".split()
            for guard in ("4 LOAD 36 LOAD OR 160 SHR @reject JUMPI",
                          "4 LOAD 160 SHR @reject JUMPI 36 LOAD 160 SHR @reject JUMPI"):
                prologue = (guard + " 0 0 TSTORE").split()
                if source[start:start+len(prologue)] == prologue:
                    start += len(prologue)
                    break
            else:
                continue
            if source[start:start+len(before)] == before:
                after = "36 LOAD 4 LOAD DUP1 0 STORE CALLER MSIZE STORE MSIZE 32 68 LOAD MSIZE 0 KECCAK"
                edits.append((start, len(before), after.split()))
        if move.reply and move.early_topic and not move.reply[1]:
            # The grant stores the two addresses at offsets 0 and 32.
            # Sample MSIZE after each store instead of pushing 32 and 64.
            # A private reply also removes the shared exit's JUMPDEST.
            if source[start:start+9] != "4 LOAD 160 SHR @reject JUMPI 4 LOAD CALLER".split():
                continue
            start += 10  # keep the spender, caller and event signature
            before = "32 64 36 LOAD DUP1 CALLER 0 STORE DUP7 MSIZE STORE MSIZE 0 KECCAK".split()
            if source[start:start+len(before)] != before:
                continue
            after = "CALLER 0 STORE MSIZE DUP4 MSIZE STORE MSIZE 36 LOAD DUP1 MSIZE 0 KECCAK"
            label = move.reply[0]
            inline.append((start, len(before), after.split()))

    if inline and not private_return:
        # Keep the shared logging epilogue when optimizing a guarded client.
        edits.extend(inline)
    elif inline:
        # Inline only a shared LOG3 followed by a complete boolean return.
        # Preserve sharing whenever any other edge still uses this label.
        reply = "LOG3 1 0 STORE 32 0 RETURN".split()
        dest = source.index(label + ":")
        edges = [i for i, op in enumerate(source) if op == "@" + label]
        if (len(edges) == len(inline) and all(source[i+1] == "JUMP" for i in edges)
                and source[dest+1:dest+2+len(reply)] == ["DEST", *reply]):
            edits.extend(inline)
            edits.extend((i, 2, reply) for i in edges)
            edits.append((dest, 2, []))
    if not edits:
        return None
    for i, n, ops in sorted(edits, reverse=True):
        source[i:i+n] = ops
    return generate.Image(source)
