"""Untrusted assembler for the two historical Exchange price continuations."""
from pathlib import Path
import argparse
import re

if __package__:
    from .generate import Image
else:
    from generate import Image

ROOT = Path(__file__).resolve().parents[1]
# Top of stack first. Each prefix maps [x,y,n] to [bad,numerator,denominator].
# The second DIV in the reverse product check also verifies a nonzero reserve.
INPUT = """
    DUP3 997 MUL SWAP3 DUP2 1000 MUL DUP5 ADD
    SWAP4 DUP4 MUL SWAP3 DUP4 DIV 997 SWAP1 DIV XOR
    SWAP1 DUP4 DIV 1000 GT OR
"""
OUTPUT = """
    SWAP2 DUP1 DUP1 1000 MUL DUP5 MUL SWAP3 SUB
    SWAP3 DUP3 DIV 1000 SWAP1 DIV XOR
    DUP3 997 MUL SWAP3 DUP4 DIV 997 XOR OR
"""


def emit(image, *, reject="reject", reply="reply",
         input_label="priceInput", output_label="priceOutput"):
    """Append both routines. The caller supplies the two continuation JUMPDESTs."""
    for name, ops, extra in [(input_label, INPUT, ""), (output_label, OUTPUT, "1 ADD")]:
        image.emit(f"{name}: DEST {ops} @{reject} JUMPI DIV {extra} @{reply} JUMP")


def binding(namespace, labels, *, reject="reject", reply="reply",
            input_label="priceInput", output_label="priceOutput"):
    """Prove both blocks against the final image in <namespace>.Code."""
    if not re.fullmatch(r"FormalEVM(?:\.[A-Za-z][A-Za-z0-9_]*)+", namespace):
        raise ValueError("expected a FormalEVM module namespace")
    a, b, r, v = [labels[k] for k in (input_label, output_label, reject, reply)]
    if any(type(n) is not int or n < 0 or n >= 24576 for n in [a, b, r, v]):
        raise ValueError("invalid price block location")
    return f"""import FormalEVM.Exchange.Price
import {namespace}.Code

namespace {namespace}
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

theorem priceInputChecked : Exchange.Price.check code {a} {r} {v} .input = true := by decide +kernel
theorem priceOutputChecked : Exchange.Price.check code {b} {r} {v} .output = true := by decide +kernel

end {namespace}
"""


def sample():
    """Two test entry points selected by calldata size, with 64 bytes of memory."""
    image = Image()
    image.emit("1 32 STORE 64 LOAD 32 LOAD 0 LOAD 96 SIZE EQ @priceInput JUMPI @priceOutput JUMP")
    image.emit("reject: DEST 0 0 REVERT")
    emit(image)
    image.emit("reply: DEST 0 STORE 32 0 RETURN")
    return image.link(), image.labels


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.parse_args()
    code, labels = sample()
    print(code.hex())
    print(labels)
