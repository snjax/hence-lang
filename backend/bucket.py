"""Untrusted first-stage linker for ABI tables with locally verified collisions."""
import argparse
import csv
from dataclasses import dataclass, replace
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = {
    "Exchange": ("experiment/uniswap/upstream/uniswap_exchange.json", "uniswap", 34),
    "ThreePool": ("experiment/curve/abi.json", "curve", 38),
}
MODES = ["high", "low", *range(1, 33)]


def index(mode, tag):
    if mode == "high":
        return tag >> 27
    if mode == "low":
        return tag & 31
    return tag % mode


def groups(tags, mode, *, sized_arms=False):
    if mode not in MODES:
        raise ValueError("unknown index mode")
    table = [[] for _ in range(32)]
    for tag in tags:
        if type(tag) is not int or not 0 <= tag < 2**32:
            raise ValueError("expected a four-byte selector")
        if tag % 256 == 0 and not sized_arms:
            raise ValueError("the omitted size guard requires a nonzero final selector byte")
        table[index(mode, tag)].append(tag)
    return table


def fixed_gate(label, tag, count):
    """Keep the ordinary PC after the optional GatedLinear.landing prologue."""
    width = 4 + 32 * count
    if width >= 256:
        raise ValueError("Fixed arm gate expects a one-byte calldata width")
    # CALLDATALOAD zero-pads inputs shorter than four bytes. A selector
    # ending in a zero byte could therefore match a truncated input.
    prologue = "DEST 4 SIZE LT @reject JUMPI" if type(tag) is int and tag % 256 == 0 else ""
    size = f"{width} SIZE LT OR" if width > 4 else ""
    return f"{label}.landing: {prologue} {label}: DEST POP VALUE {size} @reject JUMPI {label}.body:"


def fixed_layout(image, methods, stub, names=None, *, reject_pc=None):
    """Resolve the body against a trial prefix without changing the input image."""
    miss = stub[3] if reject_pc is None else reject_pc  # optional PUSH0 TLOAD PUSH1 reject JUMPI
    space = [b"\x5f" * miss, "reject:", b"\x5f" * (len(stub) - miss)]
    image = replace(image, source=space + image.source, labels={})
    data = image.link()
    targets = {tag: image.labels[(names[name] if names is not None else name) + ".landing"]
               for name, (tag, _, _) in methods.items()}
    return data, image.labels, targets


def fixed_link(image, methods, *, mode=None, compact_tail=False):
    """Link a Fixed body with a gated bucket and no fallback. Resolve PCs once
    the table size and all optional size guards are known.
    """
    tags = [tag for tag, _, _ in methods.values()]
    if not tags or len(set(tags)) != len(tags):
        raise ValueError("expected distinct method selectors in a nonempty table")
    if mode is None:
        mode = choose(tags, False, sized_arms=True)
    layout = dict(gate=True, sized_arms=True, compact_tail=compact_tail)
    stub = prefix(dict.fromkeys(tags, 0), None, mode, **layout)
    data, labels, targets = fixed_layout(image, methods, stub)
    head = prefix(targets, None, mode, **layout)
    if len(head) != len(stub) or len(data) > 24576:
        raise ValueError("invalid layout")
    return head + data[len(stub):], labels, mode


def sized(methods):
    return any(tag % 256 == 0 for tag, _, _ in methods.values())


def fixed_router(methods, route, router):
    # Preserve the stronger service certificate for legacy unsized tables.
    flag = " true" if sized(methods) else ""
    return f"theorem {router} : GatedBucket.check code {route}{flag} = true := by verify_gated_router destinations"


def fixed_entry(methods, pcs, family, *, route="route", router="router", prove_route=True):
    """Bind an ABI table to guards at arbitrary offsets in one physical scan.

    The generated order is checked as a permutation of the public rows.
    """
    widths = [4+32*n for _,n,_ in methods.values()]
    physical = ",\n    ".join(f"⟨⟨{tag}, {pc}⟩, {w}⟩" for pc,(tag,_,_),w in
                               sorted(zip(pcs,methods.values(),widths,strict=True)))
    proof = fixed_router(methods, route, router) + "\n\n" if prove_route else ""
    bound = router if sized(methods) else f"Checked.Cursor.sized {router}"
    return f"""def rows : List FixedEntry.Row := {route}.methods.zip {widths}

theorem sizes : (DSL.{family}.abi.methods.map FixedEntry.shape).Perm (rows.map FixedEntry.wire) := by
  have ids := {family}.selectors
  change (DSL.{family}.abi.methods.map (fun h => (FixedEntry.tag h,h.size))).Perm _
  rw [← List.zip_map',ids]
  decide +kernel

{proof}def physical : List FixedEntry.Row := [
    {physical}]

theorem entries : FixedEntry.Checked code {route} DSL.{family}.abi.methods rows :=
  ⟨{bound},rfl,by decide +kernel,sizes,
    Checked.Cursor.reorder (rs:=physical) (by decide +kernel) (by decide +kernel)⟩"""


def front(mode, table, *, absolute=False):
    if mode == "high":
        pick = bytes.fromhex("81601b1c")
    elif mode == "low":
        pick = bytes.fromhex("81601f16")
    else:
        pick = bytes([0x60, mode, 0x82, 6])
    jump = bytes.fromhex("1a56" if absolute else "1a60021b5600")
    return bytes.fromhex("5f3560e01c7f") + bytes(table) + pick + jump


def branch(tag, pc):
    return b"\x80\x63" + tag.to_bytes(4, "big") + b"\x14\x61" + pc.to_bytes(2, "big") + b"\x57"


def refusal(fallback):
    empty = b"" if fallback is None else b"\x5b\x36\x15\x61" + fallback.to_bytes(2, "big") + b"\x57"
    return empty + bytes.fromhex("5b5f5ffd")


class BranchOverflow(ValueError):
    """A first-level jump destination no longer fits a table entry."""


def _compact(rows, start, scale):
    """Put the largest removable alignment gap last, preserving lookup order.

    A group is DEST, n fixed-width comparisons and PUSH1 miss JUMP.
    Its rounded span contributes to every later address. Only the final
    span needs no padding, so one linear scan suffices. A long final
    group may be the only way to keep all destination bytes in range.
    """
    if len(rows) < 2:
        return rows
    lengths = [4 + 11 * len(tags) for _, tags in rows]
    padding = [-n % scale for n in lengths]
    end = start + (-start % scale) + sum(lengths) + sum(padding)
    possible = ((pad, i) for i, pad in enumerate(padding)
                if end - lengths[i] - pad < 256 * scale)
    # Ties favor the previous last entry. Keep the usual diagnostic if
    # no choice fits (prefix will raise BranchOverflow).
    _, last = max(possible, default=(0, len(rows) - 1))
    return rows[:last] + rows[last+1:] + [rows[last]]


def table_miss(gate, absolute):
    """The indexed head aligns its first refusal to a multiple of four."""
    return (49 if gate else 44) if absolute else (56 if gate else 48)


def prefix(targets, fallback, mode, *, gate=False, sized_arms=False, absolute=False,
           compact_tail=False):
    """Emit code before arbitrary external JUMPDESTs. Targets map selectors to absolute PCs."""
    if absolute and not gate and not (sized_arms and fallback is None):
        raise ValueError("absolute table requires a gated or local Fixed dispatcher")
    scale = 1 if absolute else 4
    miss = table_miss(gate, absolute)
    code = bytearray(miss) + refusal(fallback)
    table = [miss // scale] * 32
    rows = [(k, g) for k, g in enumerate(groups(targets, mode, sized_arms=sized_arms)) if g]
    if compact_tail:
        rows = _compact(rows, len(code), scale)
    for k, bucket in rows:
        code.extend(bytes(-len(code) % scale))
        if len(code) >= 256 * scale:
            raise BranchOverflow("no room for branch destination")
        table[k] = len(code) // scale
        code.append(0x5b)
        for tag in bucket:
            code.extend(branch(tag, targets[tag]))
        code.extend((0x60, miss, 0x56))
    if gate:
        reject = miss if fallback is None else miss + 7
        code[:5] = bytes((0x5f, 0x5c, 0x60, reject, 0x57))
    start = 5 if gate else 0
    head = front(mode, table, absolute=absolute)
    code[start:start+len(head)] = head
    return bytes(code)


def costs(tags, fallback, mode, *, sized_arms=False, max_depth=None):
    """Prices from selector extraction to a landing, excluding the common lock."""
    buckets = groups(tags, mode, sized_arms=sized_arms)
    if max_depth is not None and any(len(b) > max_depth for b in buckets):
        raise ValueError("bucket exceeds the dispatcher gas budget")
    paid = 42 if type(mode) is int else 40
    hits = {t: paid + 1 + 22 * (i+1) for b in buckets for i, t in enumerate(b)}
    failed = [paid + (12 + 22 * len(b) if b else 0) + (19 if fallback else 0)
              for k, b in enumerate(buckets) if type(mode) is not int or k < mode]
    return hits, failed, sum(map(bool, buckets))


def weighted_hits(hits, weights):
    return sum(hits.values()) if weights is None else sum(g * weights[t] for t, g in hits.items())


def score(tags, fallback, mode, weights=None, *, sized_arms=False, max_depth=None):
    hits, failed, occupied = costs(tags, fallback, mode, sized_arms=sized_arms, max_depth=max_depth)
    size = len(prefix(dict.fromkeys(tags, 0), 0 if fallback else None, mode, sized_arms=sized_arms))
    return {"bytes": size, "hits": hits, "sum": weighted_hits(hits, weights),
            "worst": max(hits.values()), "empty": failed[0], "unknownMax": max(failed),
            "occupied": occupied}


def choose(tags, fallback, weights=None, metric="sum", *, sized_arms=False, max_depth=None):
    """Minimize total matched gas by default. Keep declaration order within ties."""
    if metric not in ("sum", "worst", "bytes", "unknownMax"):
        raise ValueError("unknown optimization metric")
    proposals = []
    for mode in MODES:
        try:
            stats = score(tags, fallback, mode, weights, sized_arms=sized_arms, max_depth=max_depth)
        except ValueError:
            continue
        proposals.append(((stats[metric], stats["sum"], stats["bytes"], stats["worst"]), mode))
    if not proposals:
        raise ValueError("no compatible routing table")
    return min(proposals, key=lambda x: x[0])[1]


@dataclass
class Image:
    mode: str | int
    targets: dict[int, int]
    fallback: int | None
    code: bytes
    size: int


def sample_costs(tags, fallback, mode, selectors):
    """Include misses, even for empty or short calldata (right-pad selectors with zeros)."""
    hits, misses, _ = costs(tags, fallback is not None, mode, sized_arms=True)
    return {t: hits[t] if t in hits else misses[index(mode, t)] for t in selectors}


def tune(code, targets, fallback, mode, weights, *, compact_tail=False):
    """Optimize an already linked gated table using measured selector counts.

    Targets are physical landing PCs, including any short-input guards.
    The returned order and mode are required for the independent router replay.
    Keep the full suffix at its original PC, and do not raise the maximum
    chain length or the constructor calldata cost for a verbatim runtime.
    """
    if not targets or not weights or not any(weights.values()) or any(
            type(k) is not int or not 0 <= k < 2**32 or type(w) is not int or w < 0
            for k, w in weights.items()):
        raise ValueError("expected methods and nonnegative selector counts with positive total")
    options = dict(gate=True, sized_arms=True, compact_tail=compact_tail)
    head = prefix(targets, fallback, mode, **options)
    destinations = list(targets.values()) + ([] if fallback is None else [fallback])
    if (not code.startswith(head) or len(set(destinations)) != len(destinations) or
            any(type(pc) is not int or not len(head) <= pc < len(code) or code[pc] != 0x5b
                for pc in destinations)):
        raise ValueError("expected the generated gated table and distinct external destinations")
    tags = list(targets)
    depth = max(map(len, groups(tags, mode, sized_arms=True)))

    def total(order, m):
        fees = sample_costs(order, fallback, m, weights)
        return sum(fees[k] * n for k, n in weights.items())

    best = (total(tags, mode), -head.count(0))
    result = Image(mode, targets, fallback, code, len(head))
    positions = {t: i for i, t in enumerate(tags)}
    for m in MODES:
        chains = groups(tags, m, sized_arms=True)
        if max(map(len, chains)) > depth:
            continue
        # For each fixed index all comparisons have the same cost. Sort only
        # within a chain so ties preserve the original order of the ABI.
        order = tags.copy()
        for chain in chains:
            for tag, ranked in zip(chain, sorted(chain, key=lambda t: -weights.get(t, 0))):
                order[positions[tag]] = ranked
        ordered = {t: targets[t] for t in order}
        try:
            emitted = prefix(ordered, fallback, m, **options)
        except BranchOverflow:
            continue
        if len(emitted) > len(head):
            continue
        padded = emitted.ljust(len(head), b"\0")
        price = (total(order, m), -padded.count(0))
        if padded.count(0) >= head.count(0) and price < best:
            best = price
            result = Image(m, ordered, fallback, padded + code[len(head):], len(head))
    return result


def link(bodies, fallback=None, *, mode=None, weights=None, metric="sum"):
    """Bodies are bytes after the landing JUMPDEST. For custom layouts call prefix directly."""
    if not bodies:
        raise ValueError("at least one method is required")
    tags = list(bodies)
    if weights is not None:
        if set(weights) != set(tags) or any(type(n) is not int or n < 0 for n in weights.values()):
            raise ValueError("expected nonnegative integral weights for each tag")
        tags.sort(key=lambda t: -weights[t])
    if mode is None:
        mode = choose(tags, fallback is not None, weights, metric)
    size = len(prefix(dict.fromkeys(tags, 0), 0 if fallback is not None else None, mode))
    targets, tail = {}, bytearray()
    for tag in tags:
        targets[tag] = size + len(tail)
        tail += b"\x5b" + bodies[tag]
    f = None
    if fallback is not None:
        f = size + len(tail)
        tail += b"\x5b" + fallback
    code = prefix(targets, f, mode) + tail
    if len(code) > 24576:
        raise ValueError("runtime exceeds the EIP-170 limit")
    return Image(mode, targets, f, code, size)


def lean(name, signatures, image):
    """Generate obligations over the actual complete image. No method body theorem is implied."""
    if not re.fullmatch(r"[A-Z][a-zA-Z0-9]*", name):
        raise ValueError("invalid namespace")
    names = [signatures[tag] for tag in image.targets]
    if any(not re.fullmatch(r"[A-Za-z0-9_(),\[\]]+", s) for s in names):
        raise ValueError("expected canonical signatures")
    if set(signatures) != set(image.targets):
        raise ValueError("incomplete signature set")
    mode = f".divisor {image.mode}" if type(image.mode) is int else "." + image.mode
    targets = ",\n    ".join(f"⟨0x{tag:08x}, {pc}⟩" for tag, pc in image.targets.items())
    body = ",\n   ".join(", ".join(map(str, image.code[i:i+24])) for i in range(0, len(image.code), 24))
    fallback = "none" if image.fallback is None else f"some {image.fallback}"
    canonical = ",\n   ".join(map(json.dumps, names))
    return f"""import FormalEVM.IR.BucketResult
import FormalEVM.EVM.Keccak

/- Generated by backend/bucket.py. Only the dispatch prefix is certified. -/
namespace FormalEVM.Examples.{name}Router
open EVM IR IR.Bucket
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

def signatures : List String :=
  [{canonical}]

def plan : Plan := {{
  mode := {mode}
  methods := [
    {targets}]
  fallback := {fallback} }}

def code : Bytes :=
  [{body}]

theorem wired : plan.methods.map Method.tag = signatures.map methodID := by decide +kernel

theorem checked : check code plan = true := by decide +kernel

theorem dispatch (i : Input) :
    Path code i {{}} (cost plan i) ⟨target plan i,[Region.sig i],[]⟩ :=
  route i checked

end FormalEVM.Examples.{name}Router
"""


def example(name):
    path, table, n = EXAMPLES[name]
    abi = json.loads((ROOT / path).read_text())
    catalog = ROOT / f"bench/results/history/{table}.tsv"
    with catalog.open() as src:
        tags = {r["signature"]: int(r["selector"], 16) for r in csv.DictReader(src, delimiter="\t")
                if r["selector"] != "-"}
    signatures, fallback = {}, False
    for m in abi:
        if m["type"] != "function":
            continue
        if m["name"] == "__default__":
            if fallback or not m["payable"] or m["inputs"]:
                raise ValueError("unexpected fallback")
            fallback = True
            continue
        sig = m["name"] + "(" + ",".join(x["type"] for x in m["inputs"]) + ")"
        tag = tags.pop(sig)
        if tag in signatures:
            raise ValueError("ambiguous selector")
        signatures[tag] = sig
    if tags or len(signatures) != n or fallback != (name == "Exchange"):
        raise ValueError("ABI differs from recorded method set")

    def marker(i):
        return bytes([0x60, i]) + bytes.fromhex("5f5260205ff3")

    bodies = {tag: marker(i) for i, tag in enumerate(signatures, 1)}
    return signatures, bodies, marker(255) if fallback else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name in EXAMPLES:
        signatures, bodies, fallback = example(name)
        image = link(bodies, fallback)
        content = lean(name, signatures, image)
        out = ROOT / f"FormalEVM/Examples/{name}Router.lean"
        if args.check:
            if out.read_bytes() != content.encode():
                raise SystemExit(f"{out} differs")
        else:
            out.write_text(content)
        print(name, image.mode, image.size, "dispatcher bytes")


if __name__ == "__main__":
    main()
