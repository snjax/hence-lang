"""Bounded, deterministic storage proposals for opt-in transaction replay."""
from collections import Counter
from hashlib import sha256
from itertools import permutations
import sys

import auto_pack
import auto_workload
from auto_ast import invariant_terms
from verify_auto import ROOT, obj


# In addition to ordinary storage. Limits the product with router candidates.
MAX_PACKED = 5


def samples(raw, parsed):
    """A repeatable starting profile. Use an explicit workload for actual traffic."""
    def arguments(entry, n):
        values = {"uint256": n, "bool": bool(n), "address": f"0x{n:040x}"}
        try:
            return [[n, n] if arg["type"] == "tuple" else values[arg["type"]]
                    for arg in entry["inputs"]]
        except KeyError as exc:
            raise ValueError(f"no generated arguments for {exc}") from exc

    calls, ctor = [], []
    for entry in parsed["abi"]:
        if entry["type"] == "constructor":
            ctor = arguments(entry, 1)
        elif entry["type"] == "function":
            sig = entry["name"] + auto_workload.canonical(entry["inputs"])
            for n in ((0, 1) if entry["inputs"] else (0,)):
                calls.append(dict(name=f"m{len(calls)}-{entry['name'][:60]}-{n}",
                                  method=sig, args=arguments(entry, n)))
    if len(calls) > 128:
        raise ValueError("generated profile exceeds 128 calls, provide --workload")
    return obj(dict(version=1, source_sha256=sha256(raw).hexdigest(), constructor=ctor, calls=calls))


def fields(node):
    if isinstance(node, dict):
        if "scalar" in node:
            yield node["scalar"]["name"]
        else:
            for child in node.values():
                yield from fields(child)
    elif isinstance(node, list):
        for child in node:
            yield from fields(child)


def proposals(parsed, image, calls):
    """Include the --pack layout, then try individual pairs in co-access order."""
    if "constructor" in parsed or image.wide:
        return  # Both layouts require unpacked scalar slots.
    sys.path.insert(0, str(ROOT))
    try:
        from backend import auto_lanes
    finally:
        sys.path.pop(0)
    spec = parsed["ast"]["contract"]
    invariants = invariant_terms(spec)
    names = [n for n in spec["scalars"] if n in image.slots]
    bounds = auto_lanes.limits(invariants)
    eligible = [n for n in names if n in bounds and 0 <= bounds[n][0] <= bounds[n][1] < 2**256]
    if len(eligible) < 2:
        return

    plans = []
    try:
        greedy = auto_lanes.choose(names, invariants)
    except ValueError:
        pass  # No greedy layout. The reverse orientation could still fit.
    else:
        plans.append(tuple(auto_pack.Pair(**vars(pair)) for pair in greedy))

    # The score only orders proposals. The winner is decided by gasUsed.
    weight = Counter()
    for item in calls.values():
        weight[int(item["input"][2:10] or "0", 16)] += item["weight"]
    together = Counter()
    for tag, method in zip(parsed["selectors"], spec["methods"], strict=True):
        used = set(fields(method)).intersection(eligible)
        for pair in permutations(used, 2):
            together[pair] += weight[tag]
    for x, y in sorted(permutations(eligible, 2), key=together.__getitem__, reverse=True):
        width = max(1, bounds[x][1].bit_length())
        if width >= 256:
            continue
        for bias in dict.fromkeys((bounds[y][0], 0)):
            if bounds[y][1] - bias >= 1 << (256 - width):
                continue
            pair = (auto_pack.Pair(x, y, width, bias),)
            if pair not in plans:
                plans.append(pair)
        if len(plans) >= MAX_PACKED:
            break
    for idx, plan in enumerate(plans[:MAX_PACKED], 1):
        yield f"packed{idx}", dict(pinned=auto_pack.Locked({}, plan))


def observations(observed):
    """Compare decoded fields, including the deployment state and reverted calls."""
    def logical(state):
        return {k: v for k, v in state.items() if k != "words"}
    calls = {k: dict(tx, state=logical(tx["state"])) for k, tx in observed["calls"].items()}
    return dict(observed, initial=logical(observed["initial"]), calls=calls)
