#!/usr/bin/env python3
"""Contracts behind a proxy: what an unchanged proxy and unchanged code behind it prove together, and the same with a fault.

    python3 -B scripts/test_core_behind.py [NAME …] [--jobs N]
    python3 -B scripts/test_core_behind.py --write      compiles tests/core/proxied again first

The right packages have to verify, and the report has to show a successful call of each method through the proxy. Each fault has to be
refused for the reason that stands beside it. scripts/test_core_proxies.py has the proxies of all compilers without a contract behind them.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import compiled_corpus as corpus
import core
import test_core_proxies as proxies

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "tests/core/proxied"
STORED = FOLDER / "codes.json"
VERSION = "0.8.26"
SPECS = ROOT / "tests/compiled/specs"
COUNTER = ROOT / "tests/compiled/Counter/solc-0.8.26-legacy-200"
# Changes of a proxy's source. `test_core_proxies.py` has those of the part that passes calls on.
PROXIES = {
    "slot": ("slot",),
    "state": ("state",),
    "stores another address": ("slot", "sstore(slot, to)", "sstore(slot, add(to, 1))"),
    "writes a field of the code": ("slot", "sstore(slot, to)", "sstore(slot, to) sstore(0, 7)"),
    "refuses one caller": ("slot", "let ok :=", "if eq(caller(), 1) { revert(0, 0) }\n            let ok :="),
}


def compiled(name, text):
    settings = {"evmVersion": "cancun", "optimizer": {"enabled": True, "runs": 200},
                "outputSelection": {"*": {"*": ["evm.deployedBytecode", "evm.bytecode", "abi", "storageLayout", "evm.methodIdentifiers"]}}}
    said = subprocess.run([corpus.tool(corpus.solidity, VERSION), "--standard-json"], text=True, capture_output=True, check=True,
                          input=json.dumps({"language": "Solidity", "sources": {"In.sol": {"content": text}}, "settings": settings}))
    out = json.loads(said.stdout)
    if errors := [e["formattedMessage"] for e in out.get("errors", []) if e["severity"] == "error"]:
        raise RuntimeError(errors[0])
    made = out["contracts"]["In.sol"][name]
    return {"creation": made["evm"]["bytecode"]["object"], "runtime": made["evm"]["deployedBytecode"]["object"],
            "build": {"abi": made["abi"], "methods": made["evm"]["methodIdentifiers"], "storageLayout": made["storageLayout"]}}


def write():
    found = {"Meter": compiled("Meter", (FOLDER / "Meter.sol").read_text())}
    for name, (style, *change) in PROXIES.items():
        text = proxies.source(tuple(map(int, VERSION.split("."))), style)
        if change:
            assert text.count(change[0]) == 1, f"{change[0]} is not in the source once"
            text = text.replace(*change)
        found[name] = compiled("Proxy", text)
        del found[name]["build"]
    code = proxies.CLONES["EIP-1167"][0]
    found["clone"] = {"creation": f"3d602d80600a3d3981f3{code}", "runtime": code}
    STORED.write_text(json.dumps({"schema": "hence.proxied.v1", "compiler": f"solc {VERSION}", "codes": found}, indent=1) + "\n")


def hints(change):
    """A fault in hints.json."""
    def alter(out):
        path = out / "hints.json"
        rows = json.loads(path.read_text())
        change(rows)
        path.write_text(json.dumps(rows))
    return alter


def source(old, new):
    """A fault in the source, which the package has too."""
    def alter(out):
        path = out.parent / "Source.hence"
        assert path.read_text().count(old) == 1, f"{old} is not in the source once"
        path.write_text(path.read_text().replace(old, new))
        (out / "source.hence").write_text(core.joined(path))
        (out / "abi.json").write_text(core.interface(path))
    return alter


def code(old, new):
    """A fault in the code behind the proxy, with hints that know it."""
    def alter(out):
        path = out / core.BEHIND
        text = path.read_text()
        assert text.count(old) == 1 and len(old) == len(new), f"{old} is not in the code once"
        path.write_text(text.replace(old, new))
        image = core.read_image(path)
        hints(lambda h: h["implementation"].update(size=len(image), sha256=core.digest(image)))(out)
    return alter


def elsewhere(h):
    h["layout"]["entries"].append({"scalar": [9]})
    h["places"]["implementation"] |= {"entry": len(h["layout"]["entries"]) - 1, "field": 0}


def forgets(h):
    del h["implementation"]


def names(h):
    """A slot of a mapping at a fixed key, which the code never uses: the layout names its input."""
    h["layout"].setdefault("named", []).append({"words": ["0x07", "0x01"]})


# The proxy, the code behind it, the source, a change of the package, and the reason why it is refused.
CASES = {
    "counter behind a clone": ("clone", COUNTER, "Clone", None, None),
    "counter behind a slot": ("slot", COUNTER, "Counter", None, None),
    "meter behind a slot": ("slot", "Meter", "Meter", None, None),
    # `Package.Pledge` bounds the chance of a collision only for a layout without named inputs, so the report states no number.
    "meter behind a slot with a named input": ("slot", "Meter", "Meter", hints(names), None),
    # The code has a mapping in slot 0. It never uses the word itself, so the address can stand there.
    "counter behind the first slot": ("state", COUNTER, "Counter", None, None),
    # A known refusal: Vyper 0.4 reads its table of selectors with CODECOPY, and `Package.solitary` counts that as a look at
    # its own code. Behind DELEGATECALL CODECOPY reads the certified code itself, so the rule can let it pass later.
    "counter of Vyper behind a clone": ("clone", ROOT / "tests/compiled/Counter/vyper-0.4.3-legacy-gas", SPECS / "vyper-0.4/Counter.hence", None, "unsupported"),
    "the code reads another slot than the proxy": ("slot", "Meter", "Meter", hints(elsewhere), "layout"),
    "the address lies in a field of the code": ("state", "Meter", "Meter", None, "layout"),
    "the source has no field for the address": ("slot", COUNTER, "Clone", None, "layout"),
    "the proxy refuses one caller": ("refuses one caller", COUNTER, "Counter", None, "unsupported"),
    "the constructor stores another address": ("stores another address", "Meter", "Meter", None, "condition"),
    "the constructor writes a field of the code": ("writes a field of the code", "Meter", "Meter", None, "condition"),
    "the source keeps silent about the ether": ("clone", COUNTER, "Clone", source("constructor() payable", "constructor()"), "condition"),
    "the source keeps silent about the new code": ("slot", "Meter", "Meter", source("    implementation = to\n  }\n\n", "  }\n\n"), "condition"),
    "the source lets nobody replace the code": ("slot", "Meter", "Meter", source('external upgradeTo(to: address) {\n    require caller == owner else "owner"', 'external upgradeTo(to: address) {\n    require false else "owner"'), "condition"),
    "the source has another owner": ("slot", "Meter", "Meter", source("owner = caller", "owner = implementation"), "condition"),
    "a bound for the gas is too low": ("slot", "Meter", "Meter", hints(lambda h: h["methods"][1]["gas"].update(max=900)), "gas"),
    # Its constructor writes the fee into the code. Behind a proxy that constructor never runs for the proxy's state.
    "the code has a field that its constructor writes": ("clone", ROOT / "tests/compiled/Owned/solc-0.8.26-legacy-200",
                                                         SPECS / "solidity-0.8/Owned.hence", None, "unsupported"),
    "the code calls others": ("clone", ROOT / "tests/compiled/Purse/solc-0.8.26-legacy-200", SPECS / "solidity-0.8/Purse.hence", None, "unsupported"),
    "the code is missing": ("slot", "Meter", "Meter", lambda out: (out / core.BEHIND).unlink(), "bytes"),
    "the hints do not know of a proxy": ("slot", "Meter", "Meter", hints(forgets), "bytes"),
    "the hints know another code": ("slot", "Meter", "Meter", hints(lambda h: h["implementation"].update(size=1)), "hints"),
}


def lift(*args):
    run = subprocess.run([sys.executable, "-B", "-m", "backend.lift", *map(str, args)], cwd=ROOT, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr.strip() or run.stdout.strip())


def package(codes, folder, proxy, behind, name, change):
    """Writes the package as `backend.lift` makes it, and then changes it."""
    folder.mkdir()
    for where, x in (("proxy", codes[proxy]), *([("code", codes[behind])] if isinstance(behind, str) else [])):
        (folder / where).mkdir()
        for file in ("creation", "runtime"):
            (folder / where / f"{file}.hex").write_text(x[file] + "\n")
        if "build" in x:
            (folder / where / "build.json").write_text(json.dumps(x["build"]))
    path = folder / "Source.hence"
    path.write_text((FOLDER / f"{name}.hence" if isinstance(name, str) else name).read_text())
    lift("lift", behind if isinstance(behind, Path) else folder / "code", "-o", folder / "work")
    lift("link", folder / "work", path, "--proxy", folder / "proxy", "-o", folder / "package")
    if change:
        change(folder / "package")
    return path, folder / "package"


def said(source, out, wanted):
    """The reason why the package is refused, or what is missing in the report, and a text for people."""
    try:
        report = core.verify(source, out, core.BLOCK, search=wanted is None)
    except core.Rejected as exc:
        # The rows come in the order of the checks: the reason may stand in any of them, an open gas bound can come first.
        row = next((r for r in exc.open or [] if r.get("reason") == wanted), (exc.open or [{}])[0])
        reason = wanted if wanted and row.get("reason") == wanted else exc.reason
        return reason, f"{row.get('method')}: {' '.join(str(row.get('goal')).split())}"
    hashes = [core.digest(core.read_image(out / x)) for x in ("runtime.hex", core.BEHIND)]
    if [report["runtimeSha256"], report["behind"]["implementationSha256"]] != hashes:
        return "report", "the report names other codes"
    if missing := [m["signature"] for m in report["methods"] if not m["example"]]:
        return "report", f"no successful call of {', '.join(missing)}"
    if bounded := [m["signature"] for m in report["methods"] if m["gas"] is not None or not m.get("enough")]:
        return "report", f"a bound for the gas of {', '.join(bounded)}, which no theorem gives behind a proxy"
    named = bool(json.loads((out / "hints.json").read_text())["layout"].get("named"))
    if (report["storage"]["bound"] is None) != named or named != bool(report["storage"].get("unbounded")):
        return "report", f"the bound for collisions is {report['storage']['bound']}, although the layout names {'an input' if named else 'nothing'}"
    return None, f"{len(report['methods'])} methods, each with a call"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("name", nargs="*", default=[""])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        write()
    codes = json.loads(STORED.read_text())["codes"]
    core.tactics("compiled")
    if not core.compiled:
        sys.exit("no compiled tactics for this build: python3 -B scripts/core_native.py")
    todo = [(name, case) for name, case in CASES.items() if any(x in name for x in args.name)]
    with TemporaryDirectory(prefix="hence-behind-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def one(k):
            name, (*case, wanted) = todo[k]
            reason, row = said(*package(codes, Path(tmp) / str(k), *case), wanted)
            print(f"{'ok   ' if reason == wanted else 'WRONG'} {name}: {reason or 'verified'}, {row[:200]}", flush=True)
            return reason == wanted
        rows = list(pool.map(one, range(len(todo))))
    print(f"{len(rows)} packages, {rows.count(False)} wrong")
    return rows.count(False) > 0 or not rows


if __name__ == "__main__":
    sys.exit(main())
