"""Replay the Portfolio experiment with the selector mix of its original client history."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from collection import RESULTS, chain, check_gas_schedule, digest, package, tables, toolchain
from portfolio import compare, surface

BASE = RESULTS / "portfolio"
METHODS = ("deposit", "index", "cash")


def weights(report):
    """Count every attempt, including known selectors rejected by their own ABI guard."""
    names = {report["tags"][m]: m for m in METHODS}
    client = report["measurements"][0]["client"]
    counts = Counter()
    for c in report["cases"].values():
        if c["target"] == client:
            tag = c["data"][:10].ljust(10, "0")
            counts[names.get(tag, tag)] += 1
    return dict(sorted(counts.items()))


def unchanged(original, current):
    """Only the code, deployment and per-call prices of the Fixed client may vary."""
    def invariants(r):
        client, *others = r["measurements"]
        varying = ("init_bytes", "runtime_bytes", "init_sha256", "runtime_sha256",
                   "deploy", "gas", "before_first_sload_or_tstore")
        return r | dict(measurements=[{k: v for k, v in client.items() if k not in varying}, *others])

    assert invariants(original) == invariants(current)
    assert original["measurements"][0]["gas"].keys() == current["measurements"][0]["gas"].keys()


def run(path, history):
    tools = toolchain.activate()
    source, native, abi, init, rt = package("Portfolio", path, False, "fixed", call_weights=weights(history))
    # Reconstruct the selected layout from the bytes alone, without call weights.
    assert package("Portfolio", path, True, "fixed") == (source, native, abi, init, rt)
    surface(abi)
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        report = dict(tools=tools, hardfork="Cancun", source_sha256=source,
                      native_decide_facts=native, assumptions=json.loads((path/"assumptions.json").read_bytes()),
                      **compare(rpc, path))
    row = report["measurements"][0]
    assert row["init_sha256"] == digest(init) and row["runtime_sha256"] == digest(rt)
    unchanged(history, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    legacy = (BASE/"legacy/measurements.json").read_bytes()
    default = (BASE/"measurements.json").read_bytes()
    history = json.loads(legacy)
    unchanged(history, json.loads(default))
    with TemporaryDirectory() as tmp:
        report = run(Path(tmp)/"Portfolio", history)
    summary, calls = tables(report, METHODS)
    print(summary+calls, end="")
    # Histories, peers, reference images and trust assumptions were checked
    # above. Store only the client variant and bind both full reports by hash.
    delta = dict(legacy_sha256=digest(legacy), default_sha256=digest(default),
                 call_weights=weights(history), measurement=report["measurements"][0])
    for name, text in [("measurements.json", json.dumps(delta, indent=2)+"\n"),
                       ("summary.tsv", summary), ("calls.tsv", calls)]:
        path = BASE / "weighted" / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif path.read_text() != text:
            raise SystemExit(f"measurement differs from {path}")


if __name__ == "__main__":
    main()
