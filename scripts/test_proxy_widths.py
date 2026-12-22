"""Check emitted bounded relays and their length block on two parsed Auto sources."""
from pathlib import Path
import json
import sys
from tempfile import TemporaryDirectory

import lake_build
from proxy_runtime import Layout

ROOT = lake_build.ROOT
sys.path.insert(0, str(ROOT))
from backend.proxy_widths import length_block, synthesize


def reject(emit, *args):
    try:
        emit(*args)
    except ValueError:
        return
    raise AssertionError(f"{emit.__name__} accepted unsupported inputs")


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

    def trial(a, b, mode, cells, accept=True):
        block = length_block(mode, cells) if accept else b""
        relays = []
        if accept:
            for gated in (False, True):
                layout = Layout(mode, cells, 5 if gated else 0)
                for wide in (False, True):
                    code = layout.relay(100, 301, 302, wide)
                    relays.append(dict(gated=gated, wide=wide, migration=False, code=list(code)))
                    if not gated:
                        # Arbitrary migration body. Only the forwarding path is certified.
                        prefix = layout.prefix(100, 301, 302, wide)
                        relays.append(dict(gated=False, wide=wide, migration=True,
                                           code=list(prefix + bytes.fromhex("605b00"))))
        trials.append(dict(first=str(paths[a]), second=str(paths[b]), mode=mode, relays=relays,
                           cells=list(cells), block=list(block), accept=accept))

    for name in versions:
        trial(name, name + "V2", *synthesize(docs[name], docs[name + "V2"]))
    # balanceOf and targetOf share the high bucket at width 36.
    fixed = docs["FixedUnits"]
    mode, cells = synthesize(fixed, docs["FixedUnitsV2"])
    assert mode == "high" and cells[14] == 36
    trial("FixedUnits", "FixedUnitsV2", *synthesize(fixed, fixed), False)
    for broken in (cells[:-1], cells + b"\x04", b"\x03" + cells[1:]):
        trial("FixedUnits", "FixedUnitsV2", mode, broken, False)
        reject(length_block, mode, broken)
    trial("FixedUnits", "FixedUnitsV2", "divisor", cells, False)
    reject(length_block, "divisor", cells)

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

    # These pairs stress the index only. No migration compatibility is assumed.
    alloc = docs["Allocation"]
    mode, cells = synthesize(alloc, docs["Booking"])
    assert mode == "low"
    trial("Allocation", "Booking", mode, cells)
    trial("Allocation", "Booking", "high", cells, False)
    reject(synthesize, alloc, docs["Limits"])
    reject(synthesize, alloc, docs["Collision"])
    trial("Allocation", "Collision", *synthesize(alloc, alloc), False)
    for kind in ("fallback", "receive"):
        reject(synthesize, alloc, dict(alloc, abi=[*alloc["abi"], {"type": kind}]))
    for words in (["string"], ["uintHi"], ["uint"] * 8):
        contract = alloc["ast"]["contract"]
        methods = [dict(contract["methods"][0], inputs=words), *contract["methods"][1:]]
        reject(synthesize, alloc, dict(alloc, ast={"contract": dict(contract, methods=methods)}))

    lake_build.run(ROOT, "env", "lean", "--trust=0", "--run", "scripts/TestProxyWidths.lean",
                   input=json.dumps(trials), text=True, check=True)


if __name__ == "__main__":
    lake_build.build("Hence.IR.Auto.Export", "Hence.IR.Auto.BoundedRelay", "Hence.IR.Auto.ProxyGate")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        check(Path(tmp))
