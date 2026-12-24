"""Writes that a method hides behind a detour. All of them must be rejected.

    python3 -B scripts/test_core_hidden.py

A jump of the dispatcher leads to code after the end of the runtime, and from there to its old target.
Everything else keeps its place, and the hints claim enough gas for the detour. So nothing but the write
can be the reason for a rejection. To show this, a detour without a write must verify, and a rejection
counts only if a path on which the call succeeds is open.
"""
from functools import partial
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import DRIVER, ENOUGH, FAST, accept, instructions, invoke, need, parallel, read_hex, write_image

# Each source with the slot of a field that the altered method does not write.
SOURCES = {"examples/auto/Limits.hence": 0, "examples/fixed/Token.hence": 0, "examples/auto/ShareLedger.hence": 0,
           "tests/core/small/Tips.hence": 0}
JUMPS = 0x56, 0x57
JUMPDEST, JUMP, JUMPI, SSTORE = b"\x5b", b"\x56", b"\x57", b"\x55"
ROOM = 60_000


def push(n, width=None):
    data = n.to_bytes(width or max(1, (n.bit_length() + 7) // 8))
    return bytes([0x5f + len(data)]) + data


def pushes(code):
    """The place, the width and the value of each constant."""
    for pc in instructions(code):
        if 0x60 <= code[pc] <= 0x7f:
            width = code[pc] - 0x5f
            yield pc, width, int.from_bytes(code[pc + 1:pc + 1 + width])


def renumber(code, values):
    """Replace constants by others of the same width."""
    out = bytearray(code)
    for pc, width, n in pushes(code):
        if n in values:
            out[pc + 1:pc + 1 + width] = values[n].to_bytes(width)
    return bytes(out)


def writes(slot, at, back):
    """What the detour at AT does before it jumps to BACK. A slot of 9 bytes belongs to no field."""
    write = push(1) + push(slot) + SSTORE
    leave = push(back) + JUMP
    # TIMESTAMP, PUSH1 5, EQ, PUSH n, JUMPI
    test = b"\x42" + push(5) + b"\x14"
    there = at + 1 + len(test) + 3 + 1 + len(leave)
    return {"no write": leave,
            "a write to a slot of no field": push(1) + push(2**64 + 7) + SSTORE + leave,
            "a write to a field": write + leave,
            "a write in one second": test + push(there, 2) + JUMPI + leave + JUMPDEST + write + leave}


def longer(creation, runtime, new):
    """An image with a runtime that has grown at its end: the constructor copies more bytes, its arguments begin
    later, and a creation that has all of them is longer."""
    first, more = creation[:creation.index(runtime)], len(new) - len(runtime)
    least = {n for pc, width, n in pushes(first) if first.startswith(ENOUGH, pc + 1 + width)}
    sizes = least | {len(runtime), len(creation)}
    return dict(runtime=new, creation=renumber(first, {k: k + more for k in sizes}) + new)


def detours(package, bodies):
    """The method whose jump changes, and its altered images. BODIES gets the place of the detour and the way back."""
    creation, runtime = (read_hex(package / f"{k}.hex") for k in ("creation", "runtime"))
    views = {f["name"] for f in json.loads((package / "abi.json").read_text()) if f.get("stateMutability") in ("view", "pure")}
    at = len(runtime)
    for row in json.loads((package / "hints.json").read_text())["methods"]:
        # A write in a view would already fail because of static calls.
        for pc, width, n in pushes(runtime):
            if n == row["entry"] and runtime[pc + 1 + width] in JUMPS and at < 256**width and row["signature"].split("(")[0] not in views:
                images = {}
                for name, body in bodies(at, n).items():
                    new = runtime[:pc + 1] + at.to_bytes(width) + runtime[pc + 1 + width:] + JUMPDEST + body
                    images[name] = longer(creation, runtime, new)
                return row["signature"], images
    raise SystemExit(f"{package.name}: no jump to a method that writes can lead behind the code")


def altered(good, folder, method, images):
    shutil.copytree(good, folder)
    write_image(folder, **images)
    hints = json.loads((folder / "hints.json").read_text())
    for row in hints["methods"]:
        if row["signature"] == method:
            row["gas"]["max"] += ROOM
    (folder / "hints.json").write_text(json.dumps(hints))
    return folder


def notice(name, method, source, folder):
    data = invoke(DRIVER, "verify", source, folder, *FAST)
    need(data["status"] == "rejected", f"negative control '{name}' was accepted")
    paths = [row["path"] for row in data["open"] if row["method"] == method and row["reason"] in ("condition", "layout")]
    need(any(path.startswith("success") for path in paths), f"'{name}' was rejected, but not because of the write: {paths}")
    print(f"Rejected '{name}' ({data['reason']})\n", end="", flush=True)


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    count = 0
    with TemporaryDirectory(dir=ROOT / ".work", prefix="hidden-") as tmp:
        for path, slot in SOURCES.items():
            source = ROOT / path
            good = Path(tmp) / source.stem
            accept(DRIVER, "build", source, good)
            method, images = detours(good, partial(writes, slot))
            tasks = []
            for i, (name, new) in enumerate(images.items()):
                folder = altered(good, Path(tmp) / f"{source.stem}{i}", method, new)
                if name == "no write":
                    tasks.append(partial(accept, DRIVER, "verify", source, folder, *FAST))
                else:
                    tasks.append(partial(notice, f"{name} in {source.stem}.{method}", method, source, folder))
                    count += 1
            parallel(tasks, 2)
    print(f"hidden writes: {count} rejected, the same detours without a write verify for {len(SOURCES)} contracts")


if __name__ == "__main__":
    main()
