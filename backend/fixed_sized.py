"""Optimize absolute selector tables under the linked image's gas budget.

A right-padded selector can hit on short calldata. For a nonempty tuple
the existing value/length header already rejects all such inputs. Keep the
separate four-byte minimum on nullary methods. Lean checks both cases.
"""
from . import bucket, fixed_dispatch as dispatch, fixed_placement, generate


def _modes(tags, guarded):
    # Absolute tables encode each chain entry in one byte. A collision-free
    # chain takes 15 bytes, so no amount of relocation helps past the limit.
    start = bucket.table_miss(guarded, True) + len(bucket.refusal(None))
    if start + 15 * (len(tags) - 1) < 256:
        for mode in ("high", "low"):
            if len({bucket.index(mode, tag) for tag in tags}) == len(tags):
                yield mode


def _bodies(body, methods, names):
    source = body.source.copy()
    for name, (tag, count, _) in methods.items():
        if tag % 256 or not count:
            continue
        label = names[name]
        at = source.index(label + ".landing:") + 1
        check = "DEST 4 SIZE LT @reject JUMPI".split()
        if source[at:at+len(check)+1] != check + [label + ":"]:
            return
        del source[at:at+len(check)]
    yield generate.Image(source), None

    # Sink an existing full-word continuation into a scalar read, freeing
    # bytes for the table and short relocation targets. The scalar pays
    # DEST + PUSH1 instead of MSIZE (+2). Incoming jumps still see the
    # original literal 32, even if remote execution expanded memory.
    blocks = list(fixed_placement._blocks(source))
    reply = "DEST 0 STORE 32 0 RETURN".split()
    at = next((i for i, block in enumerate(blocks) if block[1:] == reply and block[0].endswith(":")), None)
    if at is None:
        return
    tail = "0 STORE MSIZE 0 RETURN".split()
    scalar = {names[k]+".body:": k for k, (_, count, view) in methods.items() if view and not count}
    label = blocks.pop(at)
    for i, block in enumerate(blocks):
        if block[-6:] != ["SLOAD"] + tail:
            continue
        # No jump or shared label between this public entry and its return.
        if len(block) >= 8 and block[-8] in scalar and block[-7].isdecimal():
            blocks[i] = block[:-5] + label
            yield generate.Image([op for b in blocks for op in b]), scalar[block[-8]]
            blocks[i] = block


def _options(body, methods, names, guarded, assemble, code=None):
    tags = tuple(t for t, _, _ in methods.values())
    modes = list(_modes(tags, guarded))
    if code is not None:
        # Only a search hint. Recreate and compare the entire image below.
        end = bucket.table_miss(guarded, True)
        modes = [mode for mode in modes if code[end-6:end] == bucket.front(mode, [], absolute=True)[-6:]]
    if not modes:
        return
    for proposal, owner in _bodies(body, methods, names):
        if code is not None:
            # All permitted modes have singleton, unpadded chains.
            start = end + len(bucket.refusal(None)) + 15 * len(tags)
            if not proposal.could_match(code, start):
                continue
        for mode in modes:
            data, _, arms, enc, _ = assemble(proposal, methods, names, tags, mode, 0, guarded)
            if enc == "absolute" and len(data) <= 24576:
                yield (data, mode, arms, "sizedAbsolute", tags), owner


def recover(code, body, methods, names, guarded, assemble):
    return next((image for image, _ in _options(body, methods, names, guarded, assemble, code)
                 if image[0] == code), None)


def improve(image, body, methods, names, guarded, assemble, plan, weights, *, savings=None):
    """Keep deployment and each valid entry within the previous budget."""
    code, mode, arms, encoding, tags = image
    if encoding != "absolute":
        return image
    counts = dispatch.profile(methods, weights) if weights is not None else dict.fromkeys(tags, 1)
    budget = dispatch.deployment(code, plan)
    hits = bucket.costs(tags, False, mode, sized_arms=True)[0]
    base = dispatch.routing(tags, mode, encoding, counts)
    best = (0, budget)
    selected = {}
    for proposal, owner in _options(body, methods, names, guarded, assemble):
        data, pick, _, kind, order = proposal
        deploy = dispatch.deployment(data, plan)
        if deploy > budget:
            continue
        header = {tag: (22 if tag % 256 == 0 and count else 0) - (2 if owner == name else 0)
                  for name, (tag, count, _) in methods.items()}
        after = bucket.costs(order, False, pick, sized_arms=True)[0]
        if any(after[t] > hits[t] + header[t] for t in tags):
            continue
        cost = dispatch.routing(order, pick, kind, counts) - sum(counts[t] * header[t] for t in tags)
        if (cost - base, deploy) < best:
            best = cost - base, deploy
            image = proposal
            selected = header
    if savings is not None and selected:
        for name, (tag, _, _) in methods.items():
            if selected[tag]:
                savings[name] = savings.get(name, 0) + selected[tag]
    return image
