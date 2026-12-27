"""What the bytes of a library prove, and what a contract may rely on when it asks one.

    python3 -B scripts/test_core_placement.py [--jobs N]

`hence build --library` moves shared mathematics to a contract of its own. Its code tests no bounds of its
arguments, so it is proved for the arguments that its hints allow. The contract that asks has to show at each call
that its arguments are among them, and it has to notice when the library fails, runs out of gas or is not there.
Every control changes one thing and has to be rejected. The engine has to be compiled before.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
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
# A root in two methods, so that the compiler shares it. The argument can be any word, so the library is a contract
# that can be verified by itself as well.
ROOTS = """contract {name} {{
{more}
  transition rootOf(a: UInt) {{
    let r = max ? {{ r^{power} <= a }}
    return r
  }}

  external view of(a: UInt) {{
    return rootOf(a)
  }}

  external view next(a: UInt, b: UInt) {{
    require b < 10
    let r = rootOf(a)
    return r + b
  }}
}}
"""
# The same contract with a certified callee.
RELIES = """  interface Root {{
    {method}(a: UInt): UInt
  }}
  endpoint Source using Root certified {callee}
  state source: Source

  constructor(from: Source) {{ source = from }}

  external far(a: UInt) {{
    let r = call source.{method}(a)
    return r
  }}
"""


def split(source):
    """The library of a contract, with the source that says what it computes."""
    program, _ = stock.lower(json.loads(core.specification(source.resolve())))
    _, out, text = placement.compile(program, ADDRESS, codegen.Options(packing=False))
    return core.Part(out.program.name, text, out.creation, out.runtime, out.hints)


def asking(source, edit=lambda nodes: nodes, library=None, address=ADDRESS):
    """A contract with its library. `edit` changes the code that asks, and `library` replaces what is asked."""
    source = source.resolve()
    spec = json.loads(core.specification(source))
    program, _ = stock.lower(spec)
    options = codegen.Options(packing=False)
    whole = placement.split

    def spoiled(*args):
        main, other = whole(*args)
        change = lambda m: replace(m, body=edit(m.body))
        return replace(main, methods=[change(m) for m in main.methods], functions={k: change(f) for k, f in main.functions.items()}), other
    placement.split = spoiled
    try:
        main, _, _ = placement.compile(program, address, options)
    finally:
        placement.split = whole
    return core.Part(program.name, core.joined(source), main.creation, main.runtime, main.hints, peers=core.relied(spec), library=library or split(source))


def without(test):
    """Leaves out one test of the answer. The compiler names them after the value that they read."""
    def edit(nodes):
        return [replace(n, blocks=tuple(edit(b) for b in n.blocks)) for n in nodes
                if not (n.op == "if" and isinstance(n.args[0], str) and n.args[0].startswith("lib'") and n.args[0].endswith(test))]
    return edit


def compiled(name, body, source):
    """A library written by hand, with a source that its bytes may or may not meet."""
    out = codegen.compile(ir.parse(f"contract {name}\n{body}"), codegen.Options(packing=False))
    return core.Part(name, source, out.creation, out.runtime, out.hints | {"requires": []})


def conditions(part, more="", others=()):
    """The conditions that stay open. None if the library is proved, or the contract with its library and with `others`
    as its callees. `more` is checked as well."""
    text = (core.certificate(part, list(others), core.BLOCK, False) if part.library else
            f"import {core.ENGINE}\nnamespace Certificate\nopen Hence Hence.Core\n\n{core.library(part, core.BLOCK)}\nend Certificate\n")
    end = "end Certificate\n"
    text = text.removesuffix(end) + more + end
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
    # The root of a word is right for every argument, that of a cube has a limit in this code.
    pot, side = split(ROOT / "examples/core/Pot.hence"), split(ROOT / "tests/core/small/SharedSide.hence")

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
    good = {"the library of Pot": pot, "the library of SharedSide": side, "a library written by hand": compiled("Lib", "method one(uint256 a) view returns (uint256) { return a }", one % "a0")}
    bad = {
        "the bounds are not named": (core.Part(**{**vars(side), "hints": side.hints | {"requires": []}}), "condition"),
        "the source claims another number": (other(source=said("z^2 <= a0", "z^2 <= a0 + 1")), "condition"),
        "the source claims a least number": (other(source=said("max ? { z^2 <= a0 }", "min ? { z^2 >= a0 }")), "condition"),
        # The last step subtracts one if the root is too large. This one adds it.
        "the result is another number": (spoiled("035f5260205ff3", "015f5260205ff3"), "condition"),
        # The steps begin at twice the number, and then seven of them are not enough for the largest arguments.
        "the first step begins too far away": (spoiled("60011c6001016001901b", "60011c6001016002901b"), "condition"),
        "a library that calls": (compiled("Lib", "method one(uint256 a) view returns (uint256) { (ok, size, x) = staticcall \"one(uint256)\"(a) at 4660\n return a }",
                                          one % "a0"), "unsupported"),
        "a library with a state": (compiled("Lib", "method one(uint256 a) view returns (uint256) { return a }",
                                            "contract Lib {\n  state x: UInt\n  external view one(a0: UInt) { return a0 }\n}\n"), "unsupported"),
    }

    root = ROOT / "tests/core/small/SharedRoot.hence"
    whole = asking(root)
    calls = {c["signature"]: c["pc"] for c in whole.hints["calls"]}
    # The token's address may be that of the library, but a call of the library also has its place. From that place only a
    # STATICCALL to the address of the library is one. Anything else counts as foreign and has to be in the specification.
    apart = f"""
example (v : Talk) (h : v.parent.cpu.pc = {calls["worth()"]}) : package.library v = none :=
  Package.library_none (by rw [h]; rfl)
example (v : Talk) (target : Nat) (input : EVM.Bytes) (other : ∀ L ∈ package.libraries, target ≠ L.place.val)
    (h : v.asks = some (.staticCall,target,input)) : package.foreign [v] = [v] :=
  Package.foreign_keep (by unfold Package.library; rw [h]; exact List.find?_eq_none.mpr fun L m => by simp [other L m]) []
example (v : Talk) (value target : Nat) (input : EVM.Bytes) (h : v.asks = some (.call value,target,input)) : package.foreign [v] = [v] :=
  Package.foreign_keep (by unfold Package.library; rw [h]) []
"""

    def priced(more):
        """The bounds of all methods differ by this much gas."""
        return whole.hints | {"methods": [m | {"gas": m["gas"] | {"max": m["gas"]["max"]+more}} for m in whole.hints["methods"]]}

    def narrow(part, top):
        """The library is proved for fewer arguments."""
        rows = [r | {"law": [["<", ["arg", 0], top]]} for r in part.hints["requires"]]
        return core.Part(**{**vars(part), "hints": part.hints | {"requires": rows}})
    with TemporaryDirectory(prefix="hence-cube-") as tmp:
        cube = Path(tmp) / "SharedRoot.hence"
        cube.write_text(root.read_text().replace("r^2 <= a", "r^3 <= a"))
        cubes = split(cube)
    assert cubes.hints["requires"][0]["signature"] == whole.library.hints["requires"][0]["signature"]
    changed = lambda **changes: core.Part(**{**vars(whole), **changes})

    def bytes_at(pc, old, new):
        """The code of the contract differs in one place, and all hints stay."""
        assert whole.runtime[pc:pc+len(old)] == old and len(old) == len(new) and whole.creation.count(whole.runtime) == 1
        runtime = whole.runtime[:pc] + new + whole.runtime[pc+len(new):]
        return changed(runtime=runtime, creation=whole.creation.replace(whole.runtime, runtime))
    asked = next(c["pc"] for c in whole.hints["calls"] if c.get("library"))
    there = lambda address: address.to_bytes(3, "big")
    named = whole.runtime.rindex(there(ADDRESS), 0, asked)
    good["a contract with a library that also calls another contract"] = dict(part=whole, more=apart)
    bad |= {
        # An account without code answers a call with success and no data.
        "the contract does not test the length of the answer": (asking(root, without("'fine")), "condition"),
        "the contract does not test whether the library failed": (asking(root, without("")), "condition"),
        "the library computes another number, and proves it": (changed(library=cubes, hints=priced(5000)), "condition"),
        "the library is proved for fewer arguments than it gets": (changed(library=narrow(whole.library, 10**29)), "condition"),
        "the bound leaves out the gas of the library": (changed(hints=priced(-1500)), "gas"),
        # The same code would run on the storage of the contract. The arguments on the stack are the same.
        "the contract lends its storage to the library": (bytes_at(asked, b"\xfa", b"\xf4"), "callee"),
        "the contract asks another address than the package says": (bytes_at(named, there(ADDRESS), there(ADDRESS-1)), "condition"),
        "the package names another address than the contract asks": (changed(hints=whole.hints | {
            "placement": whole.hints["placement"] | {"address": ADDRESS-1}}), "condition"),
        # Accounts without code in the model of the EVM, but contracts of a later fork answer there.
        **{f"the library is at the address {x:#x}, which is kept for precompiled contracts": (asking(root, address=x), "callee")
           for x in (0x2, 0xb, 0x100, 0xffff)},
        "the call of another contract is named as one of the library": (changed(hints=whole.hints | {
            "calls": [c if c.get("library") else c | {"library": True, "signature": whole.library.hints["requires"][0]["signature"]}
                      for c in whole.hints["calls"]]}), "callee"),
        "the library is asked at a place without a name": (changed(hints=whole.hints | {
            "calls": [c | {"pc": c["pc"]+1} if c.get("library") else c for c in whole.hints["calls"]]}), None),
    }
    # Nobody else has the address of a library. The proof needs that its code tells it from the contracts of the family.
    with TemporaryDirectory(prefix="hence-roots-") as tmp:
        def rooted(name, power, callee=None, method=None, **options):
            path = Path(tmp) / f"{name}.hence"
            path.write_text(ROOTS.format(name=name, power=power, more=RELIES.format(callee=callee, method=method) if callee else ""))
            return asking(path, **options)
        near = rooted("Near", 3)
        far = lambda address: rooted("Far", 2, "Near", "of", address=address)
        good["a contract and its callee have a library each"] = dict(part=far(ADDRESS+1), others=[near])
        bad["both libraries have the same address"] = far(ADDRESS), "callee", near
        method = lambda part: part.library.hints["requires"][0]["signature"].split("(")[0]
        twin = rooted("Twin", 2, "TwinLibrary", method(rooted("Twin", 2, "TwinLibrary", "of")))
        assert twin.library.name == "TwinLibrary" and method(twin) in twin.source
        bad["the callee has the code of the library"] = twin, "callee", twin.library
        # The library of the same contract with squares has the same method and another answer.
        squares = rooted("Near", 2).library
        assert squares.hints["requires"][0]["signature"] == near.library.hints["requires"][0]["signature"]
        bad["the library of the callee computes another number, and proves it"] = far(ADDRESS+1), "condition", replace(near, library=squares)

    def positive(item):
        name, x = item
        found = conditions(**x) if isinstance(x, dict) else conditions(x)
        assert found is None, f"{item[0]}: {found}"
        print(f"{item[0]}: proved, {time.time()-start:.0f} s", flush=True)

    def control(item):
        name, (part, reason, *others) = item
        found = conditions(part, others=others)
        assert found is not None, f"{name}: proved"
        assert reason is None or found[0]["reason"] == reason, f"{name}: {found[0]}"
        print(f"{name}: {found[0]['reason']}, {found[0]['goal'].splitlines()[0][:90]!r}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(positive, good.items()))
        list(pool.map(control, bad.items()))
    print(f"{len(good)} positive cases and {len(bad)} controls, {time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
