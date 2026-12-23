"""What the bytes of a library prove, and what they do not.

    python3 -B scripts/test_core_placement.py [--jobs N]

`hence build --library` moves shared mathematics to a contract of its own. Its code tests no bounds of its
arguments, so it is proved for the arguments that its hints allow. Every control changes one thing and has to
be rejected. The engine has to be compiled before.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
from backend.core import codegen, ir, placement, stock
import core

ADDRESS = 0xabc123


def split(source):
    """The library of a contract, with the source that says what it computes."""
    program, _ = stock.lower(json.loads(core.specification(source.resolve())))
    _, out, text = placement.compile(program, ADDRESS, codegen.Options(packing=False))
    return core.Part(out.program.name, text, out.creation, out.runtime, out.hints)


def compiled(name, body, source):
    """A library written by hand, with a source that its bytes may or may not meet."""
    out = codegen.compile(ir.parse(f"contract {name}\n{body}"), codegen.Options(packing=False))
    return core.Part(name, source, out.creation, out.runtime, out.hints | {"requires": []})


def conditions(part):
    """The conditions that stay open. None if the library is proved."""
    text = f"import {core.ENGINE}\nnamespace Certificate\nopen Hence Hence.Core\n\n{core.library(part, core.BLOCK)}\nend Certificate\n"
    with TemporaryDirectory(prefix="hence-library-") as tmp:
        path = Path(tmp) / "Library.lean"
        path.write_text(text)
        out, err, code = core.lean("--json", path)
    rows = [json.loads(x) for x in out.splitlines()]
    found = [json.loads(r["data"].removeprefix("hence-open ")) for r in rows if r["data"].startswith("hence-open ")]
    errors = [r["data"] for r in rows if r["severity"] == "error"]
    if code == 0 and not errors and not found:
        return None
    assert found, f"{part.name} fails for no stated reason: {errors or err}"
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    start = time.time()
    core.tactics("compiled")
    pot = split(ROOT / "examples/core/Pot.hence")

    def other(**changes):
        return core.Part(**{**vars(pot), **changes})

    def spoiled(old, new):
        """The code differs in one instruction."""
        old, new = bytes.fromhex(old), bytes.fromhex(new)
        assert pot.runtime.count(old) == 1 and len(old) == len(new), pot.runtime.hex()
        runtime = pot.runtime.replace(old, new)
        return other(runtime=runtime, creation=pot.creation.replace(pot.runtime, runtime))

    def said(old, new):
        assert pot.source.count(old) == 1, pot.source
        return pot.source.replace(old, new)
    one = f"contract Lib {{\n  external view one(a0: UInt) {{ return %s }}\n}}\n"
    good = {"the library of Pot": pot, "a library written by hand": compiled("Lib", "method one(uint256 a) view returns (uint256) { return a }", one % "a0")}
    bad = {
        "the bounds are not named": (other(hints=pot.hints | {"requires": []}), "condition"),
        "the source claims another number": (other(source=said("z^2 <= a0", "z^2 <= a0 + 1")), "condition"),
        "the source claims a least number": (other(source=said("max ? { z^2 <= a0 }", "min ? { z^2 >= a0 }")), "condition"),
        "the result is another number": (spoiled("505f5260205ff3", "5b5f5260205ff3"), "condition"),
        "the steps are half as long": (spoiled("60011b600435", "60021b600435"), "condition"),
        "a library that calls": (compiled("Lib", "method one(uint256 a) view returns (uint256) { (ok, size, x) = staticcall \"one(uint256)\"(a) at 4660\n return a }",
                                          one % "a0"), "unsupported"),
        "a library with a state": (compiled("Lib", "method one(uint256 a) view returns (uint256) { return a }",
                                            "contract Lib {\n  state x: UInt\n  external view one(a0: UInt) { return a0 }\n}\n"), "unsupported"),
    }

    def positive(item):
        found = conditions(item[1])
        assert found is None, f"{item[0]}: {found}"
        print(f"{item[0]}: proved, {time.time()-start:.0f} s", flush=True)

    def control(item):
        name, (part, reason) = item
        found = conditions(part)
        assert found is not None, f"{name}: proved"
        assert reason is None or found[0]["reason"] == reason, f"{name}: {found[0]}"
        print(f"{name}: {found[0]['reason']}, {found[0]['goal'].splitlines()[0][:90]!r}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(positive, good.items()))
        list(pool.map(control, bad.items()))
    print(f"{len(good)} libraries and {len(bad)} controls, {time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
