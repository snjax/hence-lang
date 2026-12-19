"""Physical lane isolation, a layout-pinned upgrade and a mutated shift operand."""
import argparse
from dataclasses import replace
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
import auto_pack
import auto_tune
import auto_upgrade
import auto_workload
import lake_build
import verify_auto as check

FIRST = b"""contract Bounds {
  state low, high: Nat
  constructor() { low = 2 high = 1 }
  invariant low <= 255
  invariant high <= 65535

  external setLow(value: Nat) {
    require value <= 255
    low = value
  }
  external bumpHigh(value: Nat) {
    require value <= 65535 - high
    high += value
  }
  external view a() = low
  external view b() = high
}
"""
SECOND = FIRST.replace(b"state low, high", b"state extra, high, low")


def decline(fn, message):
    try:
        fn()
    except ValueError as exc:
        if message not in str(exc):
            raise
        return
    raise AssertionError("unexpected admission: " + message)


def boundaries():
    pair = auto_pack.Pair("a", "b", 112, 1)
    row = dict(slots={"a": 0}, packing=[vars(pair)])
    assert auto_pack.read(row) == (pair,)
    assert auto_pack.physical([("b", 1)], [pair]) == [("a", 0)]
    max_args = [("a", 2**112-1), ("b", 2**144)]
    assert auto_pack.physical(max_args, [pair]) == [("a", 2**256-1)]
    for args in ([], [("a", 2**112), ("b", 1)], [("b", 2**144+1)]):
        decline(lambda: auto_pack.physical(args, [pair]), "outside")
    for item in (dict(bits=0), dict(bits=256), dict(bias=-1), dict(bits=True), dict(high="a")):
        decline(lambda: auto_pack.read(dict(row, packing=[vars(pair) | item])), "invalid")
    decline(lambda: auto_pack.read(dict(row, packing=[vars(pair)]*2)), "overlapping")


def measure(data, image, creation):
    # Expected fields are specified independently. Compare the entire EVM word
    # as well, including after a rejected carry and an oversized input.
    calls = [
        ("a", [], 2, 1, True), ("b", [], 2, 1, True),
        ("setLow", [255], 255, 1, True),
        ("setLow", [256], 255, 1, False),
        ("bumpHigh", [65534], 255, 65535, True),
        ("bumpHigh", [1], 255, 65535, False),
        ("bumpHigh", [2**256-1], 255, 65535, False),
        ("a", [], 255, 65535, True), ("b", [], 255, 65535, True),
        ("setLow", [0], 0, 65535, True), ("b", [], 0, 65535, True),
    ]
    tests = [dict(name=f"c{i}", method=n, args=a) for i, (n, a, *_) in enumerate(calls)]
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(check.obj(dict(version=1, calls=tests)), data, users, FIRST)
        observed, gas = auto_tune.measure(rpc, users, profile, creation, image)
    assert observed["initial"]["words"] == {"low": 258}
    for i, (method, _, lo, hi, ok) in enumerate(calls):
        call = observed["calls"][f"c{i}"]
        assert call["result"] == ("success" if ok else "revert") and not call["logs"]
        assert call["state"]["words"] == {"low": lo + 256*hi}
        assert call["state"]["fields"] == {"low": lo, "high": hi}
        result = {"a": lo, "b": hi}.get(method)
        assert call["output"] == ("0x" if result is None else f"0x{result:064x}")
    print("Packed writes, reads and reverts", gas, flush=True)


def stage(base, tag, raw, pins=None):
    path = base / tag
    path.mkdir()
    data = check.parse(raw)
    auto.prepare(path, raw, data, pack=pins is None, pinned=pins)
    image = check.checked_image(path, data)
    init, _, _, manifest = check.evidence(path, raw, data, create=True)
    # These files are untrusted inputs. Upgrade replay must check both proofs.
    (path / "manifest.json").write_bytes(manifest)
    return path, data, image, init


def bad_owner(path):
    # The existing method proofs still concern the same bytecode and ABI.
    # Try to reinterpret an unchanged bit of the high lane as writable.
    proof = (path / "AutoProof.lean").read_text()
    target = '.packed "low" "high" 8 0'
    assert proof.count(target) == 1
    changed = proof.replace(target, '.packed "low" "high" 9 0')
    probe = path.parent / "WrongOwner.lean"
    probe.write_text(changed[:changed.index("theorem storageMap")] +
                     changed[changed.index("theorem storageMap"):].split("\n\n", 1)[0] +
                     "\nend Hence.Generated\n")
    proc = lake_build.run(check.ROOT, "env", "lean", "--trust=0", str(probe),
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != 1 or "rfl" not in proc.stdout or "expected" not in proc.stdout:
        raise AssertionError("expected rejection of shifted ownership boundary\n" + proc.stdout)
    print("Rejected modified packed ownership in Lean", flush=True)


def bad_shift(path, data, image, init):
    # Keep both images consistent and regenerate all evidence. No stale
    # checksum, selector or cached proof can be the reason for rejection.
    rt = bytearray(image.runtime)
    start = rt.index(b"\x60\x08\x1c", image.starts[-1])
    rt[start+1] = 7
    assert init.endswith(image.runtime)
    for filename, buf in (("runtime.hex", rt), ("creation.hex", init[:-len(rt)] + rt)):
        (path / filename).write_text(f"0x{buf.hex()}\n")
    check.evidence(path, FIRST, data, create=True)
    proc = lake_build.run(check.ROOT, "env", "lean", "--trust=0", str(path / "AutoProof.lean"),
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != 1 or not any(s in proc.stdout for s in
                                      ("omega could not prove", "unsolved goals", "is not true")):
        raise AssertionError("expected failure of high-field equality in Lean\n" + proc.stdout)
    print("Rejected modified SHR in Lean", flush=True)


def derived_view(base):
    # A biased upper lane is read as high + 1. Commuting that addition
    # when normalizing a quotient must preserve the derived location.
    raw = (Path(__file__).resolve().parents[1] / "examples/auto/curves/Rate.hence").read_bytes()
    raw = raw.replace(b"112", b"96").replace(b"price()", b"ratio()")
    folder, data, image, _ = stage(base, "biased", raw)
    assert image.packing == (auto_pack.Pair("budget", "units", 96, 1),)
    check.audit(folder, raw, data, create=True)


def main(linked, gas):
    boundaries()
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        first, data, image, init = stage(base, "first", FIRST)
        pinned = auto.previous(first)
        assert pinned.slots == {"low": 0} and pinned.packing == (auto_pack.Pair("low", "high", 8, 0),)
        second, _, later, _ = stage(base, "second", SECOND, pinned)
        assert later.slots == {"extra": 1, "low": 0} and later.packing == image.packing
        a = auto_upgrade.Artifact.read(first / "source.hence", first)
        b = auto_upgrade.Artifact.read(second / "source.hence", second)
        changed = (replace(b.packing[0], bits=9),)
        for wrong in (replace(b, packing=()), replace(b, packing=changed),
                      replace(b, slots={"extra": 0, "low": 1})):
            decline(lambda: auto_upgrade.assemble(a, wrong), "migration")
        decline(lambda: auto.prepare(base, FIRST, data, pack=True, pinned=pinned), "pinned layout")
        widened = FIRST.replace(b"255", b"256")
        decline(lambda: auto.prepare(base, widened, check.parse(widened), pinned=pinned), "no longer fit")
        unbounded = FIRST.replace(b"invariant high <= 65535", b"")
        decline(lambda: auto.prepare(base, unbounded, check.parse(unbounded), pack=True), "two scalar bounds")
        print("Packed ranges, layout preservation and incompatibilities checked", flush=True)
        if gas:
            measure(data, image, init)
        if linked:
            auto_upgrade.upgrade(first / "source.hence", first, second / "source.hence", second)
            bad_owner(first)
            bad_shift(first, data, image, init)
            derived_view(base)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="check the joint certificate and mutated bytecode")
    parser.add_argument("--gas", action="store_true", help="also execute each call on Anvil")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    main(args.linked, args.gas)
