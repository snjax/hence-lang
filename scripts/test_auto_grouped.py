"""Exercise shared length gates in the optimizer and in the independent Lean checker."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto_tune
from test_auto import ROOT, WORK, parse, trial
from verify_auto import audit, checked_image, obj

sys.path.insert(0, str(ROOT))
from backend import auto_compact

# Deliberately interleave the three ABI widths. x, copy and left have
# identical bodies and the same first argument, despite different widths.
MIXED = b"""contract Views {
  external pure left(x: Nat, y: Nat) = x
  external pure x(x: Nat) = x
  external pure first() = 31
  external pure owner(a: address, allowed: bool) = a
  external pure copy(x: Nat) = x
  external pure second() = 47
  external pure right(x: Nat, y: Nat) = y
}
"""


# The last byte of each selector is zero. One selector is exactly zero.
PADDED = b"""contract Padded {
  external pure v156() = 93
  external pure blockHashAddendsInexpansible(x: Nat) = x
  external pure arm398(x: Nat) = x
  external pure read36(b: bool, a: address) = a
}
"""


# Each width introduces a distinct threshold, even the zero-argument
# method whose selector ends in 00 and could match a short, padded call.
WIDTHS = b"""contract Widths {
  external pure v156() = 93
  external pure arm398(x: Nat) = x
  external pure read36(b: bool, a: address) = a
  external pure last(x: Nat, y: Nat, z: Nat) = z
}
"""


def controls():
    for sizes in ([0]*8, [1]*8, [0, 1]*4, [1, 2, 0, 2, 1, 0, 2]):
        n = len(sizes)
        rt, entry, start = auto_compact.make(
            [0x5b000001 + i for i in range(n)], sizes, lambda *_: b"\0",
            grouped=True, fused=True)
        assert start == entry
        assert min(entry) == 9 + n*10 - 1 + 7*len(set(sizes) - {0})
        last = max(j for j, s in enumerate(sizes) if s == max(sizes))
        assert min(entry) == entry[last]
        assert rt[rt[2]:rt[2]+4].hex() == "5b5f5ffd"
    for value in (False, True):
        try:
            auto_compact.make([1, 0], [0, 1], lambda *_: b"\0", grouped=True, fused=True,
                              filter_sizes=True, filter_value=value)
        except ValueError as exc:
            assert "nonzero selectors" in str(exc)
        else:
            raise AssertionError("zero is reserved for short calldata and nonzero CALLVALUE")
    for sizes, tags, reason in (([0, 1, 2, 0, 1, 2, 0, 1], list(range(1, 9)), "gas bound"),
                                ([0, 1], [2**32, 2], "distinct"),
                                ([1, 1], [2, 2], "distinct")):
        try:
            auto_compact.make(tags, sizes, lambda *_: b"\0", grouped=True, fused=True)
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError(f"expected grouped dispatch to decline {sizes}, {tags}")


def choose(tmp, raw, checks):
    parsed = parse(raw)
    workload = obj(dict(version=1, calls=checks(parsed["selectors"])))
    package, report = auto_tune.select(tmp, raw, parsed, workload)
    best = report["candidates"][report["winner"]]
    assert best["total"] == min(r["total"] for r in report["candidates"].values())
    print(f"{len(parsed['selectors'])} arms, calls={len(report['sequence'])}, {report['winner']}",
          flush=True)
    return package, parsed, report


def mixed(tags):
    calls = []
    for tag, values, result in zip(tags, [[17, 9], [13], [], [29, 1], [23], [], [10, 83]],
                                   [17, 13, 31, 29, 23, 47, 83], strict=True):
        data = f"0x{tag:08x}" + "".join(f"{v:064x}" for v in values)
        calls.append(dict(input=data, expect="success", output=f"0x{result:064x}"))
        calls.append(dict(input=data + "ff", expect="success", output=f"0x{result:064x}"))
        calls.append(dict(input=data, value=1, expect="revert"))
        calls.append(dict(input=data[:-2], expect="revert"))
        assert tag ^ 1 not in tags
        calls.append(dict(input=f"0x{tag ^ 1:08x}" + data[10:], expect="revert"))
    # Exact boundaries, including both grouped tests and dirty upper bits.
    for n in (0, 1, 2, 3, 4, 35, 36, 37, 67):
        calls.append(dict(input=(f"0x{tags[3]:08x}" + "00"*64)[:2+n*2], expect="revert"))
    for a, b in ((2**160-1, 0), (2**160, 0), (1, 2)):
        calls.append(dict(input=f"0x{tags[3]:08x}{a:064x}{b:064x}",
                          expect="success" if a < 2**160 and b < 2 else "revert"))
    return calls


def padded(tags):
    assert tags[1] == 0 and all(t % 256 == 0 for t in tags)
    calls = []
    for tag, values, result in zip(tags, [[], [31], [7], [0, 42]], [93, 31, 7, 42], strict=True):
        full = f"0x{tag:08x}" + "".join(f"{v:064x}" for v in values)
        calls.append(dict(input=full, expect="success", output=f"0x{result:064x}"))
        for n in sorted({0, 1, 2, 3, len(full)//2 - 2}):
            calls.append(dict(input=full[:2+2*n], expect="revert"))
    return calls


def widths(tags):
    assert all(tags) and tags[0] % 256 == 0
    calls = []
    for tag, values, result in zip(tags, [[], [15], [1, 32], [7, 8, 9]], [93, 15, 32, 9], strict=True):
        data = f"{tag:08x}" + "".join(f"{x:064x}" for x in values) + 32*"ff"
        for n in (0, 1, 2, 3, 4, 5, 35, 36, 37, 67, 68, 69, 99, 100, 101, 132):
            frame = "0x" + data[:2*n]
            if n in (0, 3, 4+32*len(values), 132):
                calls.append(dict(input=frame, value=10**18, expect="revert"))
            if n < 4+32*len(values):
                calls.append(dict(input=frame, expect="revert"))
            else:
                calls.append(dict(input=frame, expect="success", output=f"0x{result:064x}"))
    return calls


def wide(tmp, linked):
    decls = []
    for n in range(4, 8):
        args = ", ".join(f"x{j}: Nat" for j in range(n))
        decls.append(f"  external pure select{n}({args}) = x{n-1}")
    raw = ("contract Wide {\n" + "\n".join(decls) + "\n}").encode()

    def checks(tags):
        calls = []
        for i, tag in enumerate(tags, 4):
            full = f"0x{tag:08x}" + "00"*(32*i - 1) + "79"
            calls.append(dict(input=full[:-2], expect="revert"))
            for data in (full, full + "ff"):
                calls.append(dict(input=data, expect="success", output=f"0x{121:064x}"))
        return calls

    _, data, report = choose(tmp, raw, checks)
    label, = (k for k in report["candidates"] if k.endswith("-filtered-value"))
    if linked:
        audit(tmp/label, raw, data, create=True, gas=True)


def eight(tmp, linked):
    # 26 + 22*8 + 21*2 + 1 = 245 exceeds the entry cap of 235.
    # Two 13-gas filters cost 229 in the same conservative model.
    raw = MIXED.replace(b"}", b"  external pure extra(y: Nat) = y\n}")

    def checks(tags):
        full = f"0x{tags[-1]:08x}{77:064x}"
        return mixed(tags[:-1]) + [dict(input=full, expect="success", output=f"0x{77:064x}"),
                                   dict(input=full[:-2], expect="revert")]

    _, data, report = choose(tmp, raw, checks)
    label, = (k for k in report["candidates"] if k.endswith("-filtered-value"))
    assert "gas bound" in report["skipped"]["grouped"]
    if linked:
        audit(tmp/label, raw, data, create=True, gas=True)


def large(tmp, linked):
    # Tables exceeding the compact budget retain indexed routing.
    methods = []
    for j in range(24):
        args = ", ".join(f"x{k}: Nat" for k in range(j % 6))
        methods.append(f"  external pure price{j}({args}) = {j}")
    raw = ("contract Catalogue {\n" + "\n".join(methods) + "\n}\n").encode()

    def checks(tags):
        calls = []
        for j, tag in enumerate(tags):
            data = f"0x{tag:08x}" + "00"*(32*(j % 6))
            calls.append(dict(input=data, expect="success", output=f"0x{j:064x}"))
            calls.append(dict(input=data[:-2], expect="revert"))
        return calls

    package, data, report = choose(tmp, raw, checks)
    if linked:
        audit(package, raw, data, create=True)
    assert not any(x["router"] == "grouped" for x in report["candidates"].values())


def truncate(image, *, filtered=False):
    code = bytearray(image.runtime)
    # Keep the creation/runtime pair consistent and alter only the second
    # group's threshold. The generated theorem must fail its bytecode check.
    pc = code.index(bytes.fromhex("6043361102" if filtered else "6044361060"))
    code[pc+1] -= 1
    image.runtime = bytes(code)


def ignore_eth(image):
    # Replace ISZERO by NOT. Retain the byte count and the plan.
    assert image.runtime[:8].hex() == "5f3560e01c341502"
    image.runtime = image.runtime[:6] + b"\x19" + image.runtime[7:]


def unsafe_zero(tmp):
    # Bypass the compiler guard in isolation. Give the assembler a
    # nonzero tag of identical width, then restore the actual selector.
    make = auto_compact.make

    def forged(tags, *args, **kwargs):
        assert 0 in tags and 1 not in tags
        rt, entries, starts = make([t or 1 for t in tags], *args, **kwargs)
        marker = bytes.fromhex("6300000001")
        assert rt.count(marker) == 1
        return rt.replace(marker, bytes.fromhex("6300000000")), entries, starts

    with patch.object(auto_compact, "make", forged):
        for router in ("filtered", "value"):
            trial(tmp/router, "Filter allowing a zero ABI selector", PADDED,
                  router=router, reject=True, reason="decide")


def main(linked):
    controls()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        package, data, report = choose(folder, MIXED, mixed)
        assert report["winner"].startswith("grouped")
        image = checked_image(package, data)
        assert image.entries[0] == image.entries[1] == image.entries[4]
        if linked:
            trial(folder/"paid", "Corrupted CALLVALUE filter", MIXED, fault=ignore_eth,
                  router="value", reject=True, reason="decide")
            audit(package, MIXED, data, create=True, gas=True)
            trial(folder/"changed", "Shortened shared ABI gate", MIXED, fault=truncate,
                  router="grouped", reject=True, reason="decide")
            trial(folder/"smaller", "Shortened filtered ABI gate", MIXED,
                  fault=lambda image: truncate(image, filtered=True),
                  router="filtered", reject=True, reason="decide")
    with TemporaryDirectory(dir=WORK) as tmp:
        package, data, report = choose(Path(tmp), PADDED, padded)
        assert any(r["router"] == "grouped" for r in report["candidates"].values())
        assert not any("-filtered" in k for k in report["candidates"])
        if linked:
            audit(Path(tmp)/"grouped", PADDED, data, create=True)
            unsafe_zero(Path(tmp))
    with TemporaryDirectory(dir=WORK) as tmp:
        _, data, report = choose(Path(tmp), WIDTHS, widths)
        label, = (k for k in report["candidates"] if k.endswith("-filtered"))
        gate = report["candidates"][label.removesuffix("-filtered")]
        mask = report["candidates"][label]
        assert mask["runtimeBytes"] + 8 == gate["runtimeBytes"]
        assert mask["weighted"]["success"] < gate["weighted"]["success"]
        assert mask["weighted"]["revert"] > gate["weighted"]["revert"]
        value = report["candidates"][label + "-value"]
        assert value["runtimeBytes"] + 1 == mask["runtimeBytes"]
        for name, call in report["profile"]["calls"].items():
            delta = mask["gas"][name] - value["gas"][name]
            assert delta < 0 if call["value"] else delta == 5
        if linked:
            audit(Path(tmp)/label, WIDTHS, data, create=True, gas=True)
            audit(Path(tmp)/(label + "-value"), WIDTHS, data, create=True, gas=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        # Repeated short requests can make an immediate revert preferable.
        empty = [dict(input="0x", weight=1000, expect="revert")]
        package, _, report = choose(Path(tmp), WIDTHS, lambda _: empty)
        assert "-filtered" not in package.name
        assert any(k.endswith("-filtered-value") for k in report["candidates"])
    with TemporaryDirectory(dir=WORK) as tmp:
        # With frequent ETH transfers, keep the early CALLVALUE reject.
        paid = [dict(input="0x", value=1, weight=1000, expect="revert")]
        package, _, report = choose(Path(tmp), WIDTHS, lambda _: paid)
        assert not package.name.endswith("-value")
        assert any(k.endswith("-filtered-value") for k in report["candidates"])
    with TemporaryDirectory(dir=WORK) as tmp:
        wide(Path(tmp), linked)
    with TemporaryDirectory(dir=WORK) as tmp:
        eight(Path(tmp), linked)
    with TemporaryDirectory(dir=WORK) as tmp:
        large(Path(tmp), linked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also replay and mutate the selected image")
    main(parser.parse_args().linked)
