"""Check emitted bounded relays and their length block on two parsed Auto sources."""
from pathlib import Path
import json
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import auto_migration
import auto_proxy
import auto_reader
import auto_recode
import lake_build
from auto_trust import Tactics
from test_auto_bank_upgrade import layout as storage_layout
from verify_fixed import ALLOWED
from proxy_runtime import Layout

ROOT = lake_build.ROOT
sys.path.insert(0, str(ROOT))
from backend.proxy_widths import length_block, synthesize


def reject(emit, *args, **kwargs):
    try:
        emit(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError(f"{emit.__name__} accepted unsupported inputs")


def migrations(high, low, shifted):
    # Exercise the storage plan and opcode replay separately from package binding.
    addresses = (100, 301, 302)
    tactics = Tactics(None)
    imports = """import Hence.IR.Auto.MigrationAdmin
import Hence.IR.Auto.BoundedRelay
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace Hence
open DSL IR.Auto
"""

    def replay(src, *, error=None, names=()):
        run = lake_build.run(ROOT, "env", "lean", "--trust=0", "--stdin", input=imports + src,
                             text=True, capture_output=True)
        output = run.stdout.strip()
        if error:
            assert run.returncode == 1 and error in output.splitlines()[0], (output, run.stderr)
            return
        assert run.returncode == 0, (output, run.stderr)
        for name, line in zip(names, output.splitlines(), strict=True):
            marker = f"'Hence.{name}' depends on axioms: ["
            assert line.startswith(marker) and line.endswith("]"), output
            assert set(line[len(marker):-1].split(", ")) <= ALLOWED, output

    def generate(count, layout):
        a = storage_layout({}, *((f"k{i}", i) for i in range(count)))
        b = storage_layout({}, *((f"k{i}", (i+1) % max(count, 2)) for i in range(count)))
        body = auto_migration.runtime(a, b, proxy=addresses)
        code = layout.runtime(addresses, body)
        assert auto_proxy.local(addresses, code, layout=layout) == body
        assert auto_migration.trace(code, proxy=addresses, layout=layout) == auto_migration.trace(
            auto_proxy.runtime(addresses, body), proxy=addresses)
        ns = f"Trial{count}"
        start = (f"namespace {ns}\n" + a.proof.replace("Hence.Generated", "Earlier")
                 + b.proof.replace("Hence.Generated", "Later") + auto_recode.proof(a, b, tactics))
        proof = auto_migration.proof(a, b, code, tactics, proxy=addresses, layout=layout)
        if count == 1:
            # k0 moves from slot 0 to slot 1. Bypass standalone comparisons
            # to ensure each part of the generated proof checks its bytes.
            reject(auto_migration.trace, code, layout=layout)
            gated = Layout(layout.mode, layout.cells, 5)
            reject(auto_migration.trace, code, proxy=addresses, layout=gated)
            for pc in (layout.delegate_pc, layout.admin_pc + 3, -5):
                damaged = bytearray(code)
                damaged[pc] ^= 1
                reject(auto_migration.trace, damaged, proxy=addresses, layout=layout)
                replay(start + proof.replace(str(list(code)), str(list(damaged))),
                       error="Application type mismatch" if pc == -5 else "Tactic `decide` proved")
            wrong = layout.runtime(addresses, bytes.fromhex("5f6001546001555f5500"))
            replay(start + auto_migration.proof(a, b, wrong, tactics, proxy=addresses, layout=layout),
                   error="omega could not prove")
        return start + proof + f"\nend {ns}\n"

    cases = [(0, high), (1, low), (4, shifted)]
    valid = "".join(generate(*case) for case in cases)
    names = [f"Trial{n}.{k}" for n, _ in cases for k in ("compatible", "relayChecked", "adminChecked", "executes")]
    replay(valid + "".join(f"#print axioms {name}\n" for name in names), names=names)
    print("Verified 3 migration plans and rejected modified relay, guard, version and source slot")


def check(base):
    versions = ["FixedUnits", "Guardian", "Reserve", "Treasury"]
    names = [*versions, *(name + "V2" for name in versions), "WideBid", "Allocation", "Booking", "Limits"]
    paths = {name: ROOT / "examples/auto" / (name + ".hence") for name in names}
    paths["Collision"] = base / "Collision.hence"
    paths["Collision"].write_text("contract Collision { state x: UInt external view upgrade() = x }")
    paths["Padded"] = base / "Padded.hence"
    paths["Padded"].write_text("""contract Padded {
  external pure v156() = 93
  external pure blockHashAddendsInexpansible(x: UInt) = x
}""")
    out = lake_build.run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", *map(str, paths.values()),
                         check=True, capture_output=True, text=True)
    docs = dict(zip(paths, map(json.loads, out.stdout.splitlines()), strict=True))
    trials = []

    def trial(a, b, mode, cells, accept=True, *, compact=True):
        block = length_block(mode, cells) if accept else b""
        relays = []
        if accept:
            for gated in (False, True):
                layout = Layout(mode, cells, 5 if gated else 0)
                for wide in (False, True):
                    code = layout.relay(100, 301, 302, wide)
                    relays.append(dict(gated=gated, wide=wide, migration=False, code=list(code)))
                    if not gated:
                        prefix = layout.prefix(100, 301, 302, wide)
                        relays.append(dict(gated=False, wide=wide, migration=True,
                                           code=list(prefix + auto_proxy.COMMIT)))
        trials.append(dict(first=str(paths[a]), second=str(paths[b]), mode=mode, relays=relays,
                           cells=list(cells), block=list(block), accept=accept, compact=compact))

    for name in versions:
        trial(name, name + "V2", *synthesize(docs[name], docs[name + "V2"]),
              compact=name not in ("FixedUnits", "Guardian"))
    # balanceOf and targetOf share the high bucket at width 36.
    fixed = docs["FixedUnits"]
    mode, cells = synthesize(fixed, docs["FixedUnitsV2"])
    assert mode == "high" and cells[14] == 36
    trial("FixedUnits", "FixedUnitsV2", *synthesize(fixed, fixed), False)
    for broken in (cells[:-1], cells + b"\x04", b"\x03" + cells[1:]):
        trial("FixedUnits", "FixedUnitsV2", mode, broken, False)
        reject(length_block, mode, broken)
    # The same cells fit a masked shift of 27, but only high is canonical.
    trial("FixedUnits", "FixedUnitsV2", "shift 27", cells, False)
    for bad in ("divisor", "shift -1", "shift 27", "shift 32"):
        reject(length_block, bad, cells)

    # Right padding can yield a real selector, including 0 for an empty call.
    padded = docs["Padded"]
    assert 0 in padded["selectors"] and all(tag % 256 == 0 for tag in padded["selectors"])
    trial("Padded", "Padded", *synthesize(padded, padded))

    # Two static tuples occupy four ABI words. Prefixes shorter than 132
    # bytes must remain short even if the missing bytes would be zero.
    wide = docs["WideBid"]
    mode, cells = synthesize(wide, wide)
    assert 132 in cells
    trial("WideBid", "WideBid", mode, cells)
    # At these fees counting two arguments instead of four wire words
    # would also overstate the floor at the correct joint budget by one.
    def metered(fee):
        return SimpleNamespace(abi=wide["abi"], contract=wide["ast"]["contract"], fees=(fee, 0))

    first, second = metered(3000), metered(3023)
    assert auto_reader.rights(first, second)[0] == ("quote", 7892, 7915)
    assert next(auto_reader.joint(first, second)) == ("quote", 7892, 7915, 7915, 27)

    # These pairs stress the index only. No migration compatibility is assumed.
    alloc = docs["Allocation"]
    mode, cells = synthesize(alloc, docs["Booking"])
    assert mode == "low"
    trial("Allocation", "Booking", mode, cells, compact=False)
    trial("Allocation", "Booking", "high", cells, False)
    shifted = Layout.propose(alloc, docs["Limits"])
    assert shifted.mode == "shift 1"
    trial("Allocation", "Limits", shifted.mode, shifted.cells)
    # Each one-bit selector needs a different width from zero. A window
    # spanning bits k and k+4 is unique. No window spans bits 0 and 31.
    def at(bit):
        return dict(alloc, selectors=[0, 1 << bit])

    for k in range(28):
        mode, cells = synthesize(at(k), at(k + 4))
        assert length_block(mode, cells)[36] == 224 + k
    reject(synthesize, at(0), at(31))
    reject(synthesize, alloc, docs["Collision"])
    trial("Allocation", "Collision", *synthesize(alloc, alloc), False)
    for kind in ("fallback", "receive"):
        reject(synthesize, alloc, dict(alloc, abi=[*alloc["abi"], {"type": kind}]))
    for words in (["string"], ["uintHi"], ["uint"] * 8):
        contract = alloc["ast"]["contract"]
        methods = [dict(contract["methods"][0], inputs=words), *contract["methods"][1:]]
        reject(synthesize, alloc, dict(alloc, ast={"contract": dict(contract, methods=methods)}))

    migrations(Layout.propose(fixed, docs["FixedUnitsV2"]), Layout.propose(alloc, docs["Booking"]), shifted)
    lake_build.run(ROOT, "env", "lean", "--trust=0", "--run", "scripts/TestProxyWidths.lean",
                   input=json.dumps(trials), text=True, check=True)


if __name__ == "__main__":
    lake_build.build("Hence.IR.Auto.Export", "Hence.IR.Auto.BoundedMigration", "Hence.IR.Auto.ProxyGate")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        check(Path(tmp))
