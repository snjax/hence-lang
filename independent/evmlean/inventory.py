"""Linear disassembly of the ten committed backend and Quota bundles."""
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent

# Model dispatch locations. This is a review checklist. The Lean proofs in
# Step.lean concern exactly the Supported subset, not every row below.
PURE = {0x00, 0x01, 0x02, 0x03, 0x04, 0x06, 0x09, 0x10, 0x11, *range(0x14, 0x1D),
        0x34, 0x35, 0x36, 0x38, 0x39, 0x50, 0x51, 0x52, 0x56, 0x57, 0x58, 0x59,
        0x5B, *range(0x5F, 0xA0), 0xF3, 0xFD}
STORAGE = {0x20, 0x33, 0x54, 0x55, *range(0xA0, 0xA5)}
WORLD = {0x30, 0x31, 0x37, 0x3B, 0x3D, 0x3E, 0x47, 0x5A, 0x5C, 0x5D, 0xF1, 0xF4, 0xFA}
BRIDGED = {int(x, 16) for x in re.findall(
    r": Supported (0x[0-9a-f]{2}) ", (HERE / "Step.lean").read_text())}


def disassemble(data):
    pc = 0
    while pc < len(data):
        opcode = data[pc]
        yield pc, opcode
        pc += 1
        if 0x60 <= opcode <= 0x7F:
            pc += opcode - 0x5F
            if pc > len(data):
                raise ValueError(f"truncated PUSH ending at {pc}")


def read(path):
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def bundles():
    for folder, suffix in (("backend", "creation"), ("FormalEVM/Upgrade", "init")):
        for runtime in sorted((ROOT / folder).glob("*.runtime.hex")):
            name = runtime.name.removesuffix(".runtime.hex")
            code = read(runtime)
            init = read(runtime.with_name(f"{name}.{suffix}.hex"))
            if not code or not init.endswith(code):
                raise ValueError(f"{runtime} has no exact initcode suffix")
            yield name, init[:-len(code)], code


def stable_product_sites(runtime):
    source = (ROOT / "FormalEVM/Stable/Code.lean").read_text()
    words = re.search(r"def code : EVM.Bytes := \[([0-9,\s]+)\]", source)
    if not words or bytes(map(int, words.group(1).split(","))) != runtime:
        raise ValueError("Stable.code and stable.runtime.hex differ")
    sites = re.search(r"def productSites : List Nat := \[([0-9,\s]+)\]",
                      (HERE / "Stable.lean").read_text())
    fragment = bytes.fromhex("5f1982820991028082109080920303")
    observed = [pc for pc, _ in disassemble(runtime) if runtime.startswith(fragment, pc)]
    if not sites or list(map(int, sites.group(1).split(","))) != observed:
        raise ValueError(f"expected Stable product sites {observed}")
    return observed


def main():
    count = Counter()
    products = []
    if not BRIDGED or BRIDGED - PURE:
        raise ValueError("unexpected Supported declaration")
    print("bundle         init bytes   runtime bytes   instructions   bridged")
    for name, constructor, runtime in bundles():
        if name == "stable":
            products = stable_product_sites(runtime)
        local = Counter(op for part in (constructor, runtime) for _, op in disassemble(part))
        count.update(local)
        print(f"{name:14} {len(constructor):10} {len(runtime):15} {local.total():14}"
              f" {sum(local[x] for x in BRIDGED):12}")
    if not products:
        raise ValueError("missing Stable product sites")
    print("Stable product PCs", *products)
    for label, ops in (("bridged", BRIDGED), ("other pure", PURE - BRIDGED),
                       ("storage", STORAGE), ("world", WORLD)):
        used = sorted(ops.intersection(count))
        cells = " ".join(f"{x:02x}={count[x]}" for x in used)
        print(f"{label:10}  {len(used):2} opcodes  {sum(count[x] for x in used):4}  {cells}")
    unassigned = set(count) - PURE - STORAGE - WORLD
    if unassigned:
        raise ValueError(f"unassigned opcodes: {[hex(x) for x in sorted(unassigned)]}")
    print(f"total       {len(count):2} opcodes  {count.total():4}")


if __name__ == "__main__":
    main()
