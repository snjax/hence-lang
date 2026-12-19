"""Cancun experiment on short Fixed routers. Never writes packages or snapshots.

Two controls come from hence.py with native trust. Every other image is an
unverified experiment. In particular, testing lock behavior under callbacks
does not prove the gas or call behavior of arbitrary external contracts.
"""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from collection import (COLLECTION, ROOT, TokenFixture, chain, check_gas_schedule,
                        compare, isolated, measure, package, surface, toolchain)
from deposits import DEPOSITS
from backend import constructor, fixed_remote, fixed_sends, fixed_update_image, generate
import fixed_views


def blueprint(name):
    """Use the compiler's own arm bodies and constructor layout from the DSL."""
    src = fixed_views.prelude(ROOT / f"examples/fixed/{name}.lean")
    plan, views, updates, methods, _, remotes, sends, _ = fixed_views.propose(src, name)
    reads = tuple(fixed_remote.Read.parse({k: v for k, v in r.items() if k != "method"}) for r in remotes)
    calls = tuple(fixed_sends.Send.parse(r) for r in sends)
    body, labels = fixed_update_image._body(updates, views, methods, reads, calls, lock_local=False)
    return {k: v for k, v in plan.items() if k != "width"}, methods, labels, body


def fragments(body, labels, methods):
    """Restrict the experiment to independent arms with ordinary non-aliasing tags."""
    assert 1 <= len(methods) <= 3
    assert all(2**24 <= tag < 2**32 and tag % 256 for tag, _, _ in methods.values())
    offsets = sorted((body.source.index(label+".landing:"), name) for name, label in labels.items())
    assert offsets[0][0] == 0
    for i, (start, name) in enumerate(offsets):
        end = offsets[i+1][0] if i+1 < len(offsets) else len(body.source)
        arm = body.source[start:end]
        label = labels[name]
        split = arm.index(label+".body:")
        assert arm[1:5] == [label+":", "DEST", "POP", "VALUE"]
        assert arm[split-2:split] == ["@reject", "JUMPI"]
        assert all(not op.startswith("@") or op == "@reject" for op in arm)
        assert arm[-1] in ("STOP", "RETURN") or (end == len(body.source) and arm[-1] == "TSTORE")
        yield name, (arm[5:split-2], arm[split+1:])


def experiment(methods, labels, blocks, order, terminal, fused):
    """Two independent changes: merge the last match and/or sink the gate.

    With a sunk gate, 'fused' identifies arms sharing a JUMPI for ABI and
    transient checks. Other arms skip TLOAD on ABI failure. A zero-length
    set means separate checks on every arm. None keeps the entry TLOAD.
    """
    early = fused is None
    out = generate.Image()
    if early:
        out.emit("0 TLOAD @reject JUMPI")
    out.emit("0 LOAD 224 SHR")
    for name in order[:-1] if terminal else order:
        out.emit(f"DUP1 {methods[name][0]} EQ @{labels[name]} JUMPI")
    reject = "reject: DEST 0 0 REVERT"
    if not terminal:
        out.emit(reject)
    physical = list(blocks)
    if terminal:
        physical.remove(order[-1])
        physical.insert(0, order[-1])
    for name in physical:
        merged = terminal and name == order[-1]
        if merged:
            out.emit(f"{methods[name][0]} XOR VALUE OR")
        else:
            out.emit(f"{labels[name]}: DEST POP VALUE")
        abi, body = blocks[name]
        out.source.extend(abi)
        if not early and name in fused:
            out.emit("0 TLOAD OR")
        out.emit("@reject JUMPI")
        if not early and name not in fused:
            out.emit("0 TLOAD @reject JUMPI")
        out.source.extend(body)
        # Preserve implicit end-of-code STOP when a tail moves away from EOF.
        if body[-1] == "TSTORE" and (merged or name != physical[-1]):
            out.emit("STOP")
        if merged:
            out.emit(reject)
    return out.link()


def run(root, profile, existing):
    default = root / "default"
    src, _, abi, init, rt = package(profile.name, default, existing, "fixed")
    surface(abi, profile)
    plan, methods, labels, body = blueprint(profile.name)
    blocks = dict(fragments(body, labels, methods))
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        with isolated(rpc):
            trial = compare(rpc, default, profile)
        base = trial["measurements"][0]
        real = {k: c for k, c in trial["cases"].items() if c["target"] == base["client"]}
        by_tag = {tag: name for name, (tag, _, _) in methods.items()}
        weights = Counter(by_tag.get(int(c["data"][2:10].ljust(8, "0"), 16)) for c in real.values())
        misses = weights.pop(None, 0)
        # Include recognized selectors on failed/malformed invocations, too.
        print(f"matched {dict(weights)}, unmatched {misses}", flush=True)
        weighted = package(profile.name, root / "weighted", existing, "fixed", call_weights=None if existing else weights)
        assert (src, abi) == (weighted[0], weighted[2])
        controls = {(init, rt): "default", weighted[3:]: "weighted"}
        seen = set()

        def cost(row):
            return sum(row["gas"][k] for k in real)

        solar = min((r for r in trial["measurements"] if any(label.startswith("solar/") for label in r["labels"])),
                    key=lambda r: (r["deploy"] + cost(r), r["runtime_bytes"]))
        success = [k for k, c in real.items() if c["ok"]]
        print("control order terminal lock_OR bytes deploy calls vs_Solar ok_delta fail_delta worst_ok_delta")

        def report(row, size, label, order="-", terminal="-", fused="-"):
            deltas = {k: row["gas"][k] - base["gas"][k] for k in real}
            ok = sum(deltas[k] for k in success)
            print(label, order, terminal, fused, size, row["deploy"], cost(row), cost(row)-cost(solar),
                  ok, sum(deltas.values())-ok, max(deltas[k] for k in success), flush=True)

        report(solar, solar["runtime_bytes"], "Solar")
        f = TokenFixture(rpc, default, profile.abi)
        for order in permutations(methods):
            route = "".join(str(list(methods).index(name)) for name in order)
            for terminal in (False, True):
                for mask in range(-1, 1 << len(methods)):
                    fused = None if mask == -1 else {name for i, name in enumerate(methods) if mask & (1 << i)}
                    rt = experiment(methods, labels, blocks, order, terminal, fused)
                    candidate = (constructor.creation(rt, **plan), rt)
                    label = controls.get(candidate, "EVM-only")
                    assert (candidate in controls) == (not terminal and mask == -1 and
                        list(order) in (list(methods), sorted(methods, key=lambda m: -weights[m])))
                    if candidate in controls:
                        seen.add(candidate)
                    with isolated(rpc):
                        row, cases = measure(f, *candidate, profile)
                    assert cases == trial["cases"] and row["client"] == base["client"]
                    if label == "default":
                        assert row["gas"] == base["gas"] and row["deploy"] == base["deploy"]
                    report(row, len(rt), label, route, int(terminal), "entry" if fused is None else mask)
        assert seen == controls.keys()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--collection", action="store_true", help="use the existing three-arm Collection history")
    parser.add_argument("--packages", type=Path, help="verify prebuilt default/ and weighted/ packages")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    with TemporaryDirectory() as tmp:
        run(args.packages.resolve() if args.packages else Path(tmp),
            COLLECTION if args.collection else DEPOSITS, args.packages is not None)


if __name__ == "__main__":
    main()
