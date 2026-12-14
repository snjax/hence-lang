"""Measure per-method CALLVALUE checks against the shared dispatcher on Cancun."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from auto_compare import START, digest, measure, raw, scenario, source
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "scripts"))
import auto

OUTPUT = toolchain.HERE / "results/dispatch.json"
DEFAULT = {"Product": "local", "Allocation": "fused"}
INITIAL = {"Product": dict(x=1_000_000, y=5_000_000), "Allocation": START["Allocation"]}
SIGNATURES = {"Product": ["sell(uint256)"], "Allocation": ["allocate(uint256,uint256)", "available()"]}


def sales(tag):
    """Evaluate sell against mathematical reserves and preserve both on every revert."""
    x, y = INITIAL["Product"].values()
    cases = {}
    canonical = tag + word(1200)
    for key, data, value in (
        ("first", canonical, 0), ("again", tag + word(700) + b"\xff", 0),
        ("zero", tag + word(0), 0), ("max", tag + word(MAX), 0),
        ("short", canonical[:-1], 0), ("value", canonical, 1),
        ("unknown", bytes([tag[0] ^ 1]) + canonical[1:], 0),
        ("noSelector", b"", 0), ("afterFailures", canonical, 0),
    ):
        amount = int.from_bytes(data[4:36], "big")
        ok = data[:4] == tag and len(data) >= 36 and not value and amount + x < 2**112
        output = "0x"
        if ok:
            weighted = 997 * amount
            paid = weighted * y // (1000 * x + weighted)
            x, y, output = x + amount, y - paid, raw(paid)
            assert x * y >= 5_000_000_000_000
        mode = "staticViolation" if ok else "revert"
        cases[key] = dict(input="0x"+data.hex(), value=value, status=ok, output=output,
                          static=None if value else mode, state=dict(x=x, y=y))
    return cases


def compile_pair(folder, name):
    paths = {}
    for mode in ("local", "fused"):
        path = folder / (name + "-" + mode)
        auto.build(source(name), path, router=None if mode == DEFAULT[name] else mode)
        paths[mode] = path
    return paths


def compare(rpc, name, paths):
    tags = {s.split("(")[0]: bytes.fromhex(rpc.keccak(s.encode())[2:10]) for s in SIGNATURES[name]}
    cases = sales(tags["sell"]) if name == "Product" else scenario(name, tags)
    rows = {}
    layout = None
    for mode, path in paths.items():
        plan = json.loads((path / "plan.json").read_bytes())
        assert plan["mode"] == mode
        codes = (hexfile(path / "creation.hex"), hexfile(path / "runtime.hex"))
        pair = plan["slots"], plan["derived"]
        assert layout is None or layout == pair
        layout = pair
        with isolated(rpc):
            rows[mode] = measure(rpc, *codes, *pair, INITIAL[name], tags, cases)
        row = rows[mode]
        print(name, mode, row["runtime_bytes"], row["deploy"], row["gas"]["first"], row["gas"]["again"])
    local, shared = rows["local"], rows["fused"]
    assert local["runtime_bytes"] - shared["runtime_bytes"] == 2 * len(tags) - 3
    for key, case in cases.items():
        if case["status"]:
            assert local["gas"][key] == shared["gas"][key] - 5
    return dict(default=DEFAULT[name], source_sha256=digest(source(name).read_bytes()),
                initial=INITIAL[name], slots=layout[0], derived=layout[1], cases=cases, measurements=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    report = dict(anvil=toolchain.TOOLS["anvil"][0], hardfork="Cancun")
    with TemporaryDirectory() as tmp:
        packages = {name: compile_pair(Path(tmp), name) for name in DEFAULT}
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            print("contract mode runtime_B deploy_gas first_write second_write")
            for name, paths in packages.items():
                report[name] = compare(rpc, name, paths)
    encoded = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUTPUT.write_text(encoded)
    elif OUTPUT.read_text() != encoded:
        raise SystemExit(f"measurement differs from {OUTPUT}")


if __name__ == "__main__":
    main()
