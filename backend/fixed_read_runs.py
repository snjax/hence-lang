"""Outline identical runs of strict external reads in locked action bodies.

The original arm still acquires the lock and executes all its own guards.
A literal continuation below the arm's stack survives the shared calls.
The normal remote lifter recovers all jumps from the linked bytes.
"""
from collections import Counter
from dataclasses import dataclass

from . import generate, lift


@dataclass(frozen=True)
class Site:
    name: str
    start: int
    first: int
    last: int  # exclusive end of the final helper return
    depth: int  # words above the hidden return PC after the last reply


def _height(ops, depth=0):
    """Accept only straight-line words with direct rejection edges."""
    for i, op in enumerate(ops):
        if op.isdecimal() or (op == "@reject" and ops[i+1:i+2] == ["JUMPI"]):
            depth += 1
        elif op.startswith("DUP") and int(op[3:]) <= depth:
            depth += 1
        elif op.startswith("SWAP") and int(op[4:]) < depth:
            continue
        elif op == "JUMPI" and i and ops[i-1] == "@reject" and depth >= 2:
            depth -= 2
        elif op in ("MUL", "XOR") and depth >= 2:
            depth -= 1
        elif (entry := lift.OPS.get(generate.OPS.get(op))) and depth >= entry[1]:
            depth += entry[2] - entry[1]
        else:
            return None
    return depth


def _runs(ops, groups, names, borrowed):
    """Match two or more cached destinations and their dedicated return PCs."""
    labels = {op[:-1]: i for i, op in enumerate(ops) if op.endswith(":")}
    references = Counter(ops)
    runs = {}
    width = 7 if borrowed else 8
    for i, group in enumerate(groups):
        call = group[0][0]
        if len(group) != 1 or call.reads[:2] != (0, 1):
            continue
        start = labels[names[call.name] + ".body"] + 1
        if ops[start:start+3] != ["1", "0", "TSTORE"]:
            continue
        start += 3
        first = labels.get(f"received{i}_0", 0) - (width - 2)
        if first < start or (depth := _height(ops[start:first])) is None:
            continue
        key = []
        at = first
        for j in range(len(call.reads)):
            # A round leaves its cached target and reply on the stack.
            # Recognise the private PC and shared helper, never its name
            # in the source program or the concrete address in storage.
            chunk = ops[at:at+width]
            label = f"received{i}_{j}"
            prefix = ["SLOAD", "@"+label] + ([] if borrowed else ["DUP2"])
            if (len(chunk) != width or not chunk[0].isdecimal() or chunk[1:-4] != prefix
                    or not chunk[-4].startswith("@readContext") or chunk[-3:] != ["JUMP", label+":", "DEST"]
                    or references["@"+label] != 1):
                break
            key.append((chunk[0], chunk[-4]))
            at += width
        # Access to the hidden PC must fit in DUP1 .. DUP16.
        if len(key) >= 2 and depth + len(key)*2 <= 16:
            runs.setdefault((depth, tuple(key)), []).append(Site(call.name, start, first, at, depth+2*len(key)))
    return [sites for sites in runs.values() if len(sites) > 1]


def _suffix(ops, sites):
    """Extend only through a whole identical guard, never part of a checked op."""
    size = 0
    anchor = sites[0]
    for i in range(len(ops) - max(s.last for s in sites)):
        op = ops[anchor.last+i]
        if op.endswith(":") or any(ops[s.last+i] != op for s in sites[1:]):
            break
        if op == "JUMPI":
            size = i + 1
    if size:
        depth = _height(ops[anchor.last:anchor.last+size], anchor.depth)
        if depth is not None and depth < 16:
            return size, depth
    return 0, 0


def alternatives(image, groups, names, weights, *, all_owners, borrowed=False):
    """Compare tail forwarding with a longer outlined checked prefix.

    Pick one group by the number of repeated reads. This keeps owner
    discovery linear when matching an archive without its original weights.
    """
    ops = image.source
    runs = _runs(ops, groups, names, borrowed)
    if not runs:
        return
    sites = max(runs, key=lambda ss: (ss[0].last - ss[0].first) * (len(ss) - 1))
    # Try the hottest entry first so equal-cost ties retain the original layout.
    # Replay has no weights and visits every site in source order.
    hot = max(sites, key=lambda s: (weights or {}).get(s.name, 0))
    owners = [hot]
    if all_owners:
        owners.extend(s for s in sites if s != hot)
    size, height = _suffix(ops, sites)
    for owner in owners:
        for n in ((size, 0) if size else (0,)):
            result, penalty = [], {}
            cursor = 0
            for site in sorted(sites, key=lambda s: s.start):
                ret = f"resume{site.start}"
                result.extend(ops[cursor:site.start])
                result.append("@" + ret)
                result.extend(ops[site.start:site.first])
                if site == owner:
                    result.extend(("readRun:", "DEST"))
                    if n:
                        # The arm retains the returned words and locals.
                        result.extend(ops[site.first:site.last+n])
                        result.extend((f"DUP{height+1}", "JUMP"))
                    else:
                        # Replace the final helper's private return literal
                        # with the arm continuation below the cached words.
                        end = site.last - (5 if borrowed else 6)
                        result.extend(ops[site.first:end])
                        result.append(f"DUP{site.depth}")
                        result.extend(ops[end+1:site.last-2])
                else:
                    result.extend(("@readRun", "JUMP"))
                result.extend((ret+":", "DEST"))
                # PUSH the outer PC (3). Tail forwarding swaps the inner
                # PUSH for DUP at equal cost, otherwise return via
                # DUP/JUMP/DEST (12). Charge each possible entry separately.
                penalty[site.name] = -(1 if site == owner else 12) - (15 if n else 3)
                cursor = site.last+n
            result.extend(ops[cursor:])
            yield generate.Image(result), penalty
