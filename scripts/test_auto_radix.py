"""Measure and replay full-width products with fixed-point binary rates.

    python3 scripts/test_auto_radix.py --linked --gas
"""
import argparse
from contextlib import nullcontext
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import auto_tune
import auto_workload
from test_auto import ROOT, WORK, auto, checked_image, literal, parse, trial
from test_auto_branches import ops
from test_auto_word import MAX
from verify_auto import audit, obj
from backend import auto_stack

Q96 = (ROOT / "examples/rates/FixedPoint.hence").read_bytes()
Q128 = (Q96.replace(b"2^96", b"2^128")
        .replace(b"k < radix", b"k <= radix - 1")
        .replace(b"x * k", b"k * x"))


def measure(raw, data, image, init, bits):
    radix = 1 << bits
    args = [(0, 0), (MAX, 0), (MAX, 1), (radix-1, radix-1),
            (MAX//(radix-1), radix-1), (MAX//(radix-1)+1, radix-1),
            (MAX-1, radix-1), (MAX, radix-1), (0, radix), (MAX, radix+1), (MAX, MAX)]
    calls = [dict(name=f"c{i}", method="quote", args=[x, k])
             for i, (x, k) in enumerate(args)]
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(obj(dict(version=1, calls=calls)), data, users, raw)
        observed, gas = auto_tune.measure(rpc, users, profile, init, image)
    for i, (x, k) in enumerate(args):
        row = observed["calls"][f"c{i}"]
        assert row["result"] == ("success" if k < radix else "revert")
        assert row["output"] == (f"0x{x*k//radix:064x}" if k < radix else "0x")
        assert not row["logs"] and row["state"] == observed["initial"]
    print("deploy", gas["deploy"], "8 success + 3 revert", gas["weighted"], flush=True)
    return gas


def shifted(image):
    # Keep a valid shift instruction and stack but extract one extra bit.
    code = bytearray(image.runtime)
    pc, = [i for i, op in ops(code, image.starts[0]) if op == 0x19]
    assert code[pc+1:pc+4] == bytes([0x60, 160, 0x1c])
    code[pc+2] = 159
    image.runtime = bytes(code)


def compile_one(base, label, raw, data):
    folder = base / label
    folder.mkdir()
    # Only disable the new candidate family. Same router, frontend,
    # optimizer and independent proof generator in the comparison.
    with (patch.object(auto_stack, "wide_radices", return_value=set())
          if label == "plain" else nullcontext()):
        auto.prepare(folder, raw, data, early_exits=label == "fast")
    image = checked_image(folder, data)
    init = literal(folder, "creation.hex", 49152)
    return folder, image, init


def compare(base, raw, bits, linked, gas):
    base.mkdir()
    data = parse(raw)
    seen = set()
    for mode in ("plain", "default", "fast"):
        folder, image, init = compile_one(base, mode, raw, data)
        code = image.runtime
        if code in seen:
            continue
        seen.add(code)
        print(f"Q{bits}", mode, len(init), "creation bytes,", len(code), "runtime bytes", flush=True)
        body = {op for _, op in ops(code, image.starts[0])}
        if mode == "plain":
            assert {4, 6} <= body
            size = len(code)
        else:
            assert {0x16, 0x1c} <= body and not body.intersection({4, 6})
            assert len(code) < size
        if gas:
            fees = measure(raw, data, image, init, bits)
            if mode == "plain":
                before = fees
            else:
                assert fees["deploy"] < before["deploy"]
                assert fees["weighted"]["success"] < before["weighted"]["success"]
                assert all(n <= before["gas"][k] for k, n in fees["gas"].items())
        if linked:
            audit(folder, raw, data, create=True)
    assert len(seen) == (3 if bits == 96 else 2)


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        # The full radix is shared with the inclusive guard. Duplicating a
        # mask and retaining this large literal would increase runtime size.
        raw = Q96.replace(b"k < radix", b"k <= radix")
        data = parse(raw)
        bodies = [compile_one(base, mode, raw, data)[1].runtime
                  for mode in ("plain", "default", "fast")]
        assert len(set(bodies)) == 1
        compare(base / "Q96", Q96, 96, linked, gas)
        compare(base / "Q128", Q128, 128, linked, gas)
        if linked:
            trial(base / "bad", "Incorrect low-bit mask", Q96, fault=shifted, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay proofs and negative control")
    parser.add_argument("--gas", action="store_true", help="compare transactions on Anvil")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    main(args.linked, args.gas)
