"""Relocatable, checked pair of V1 liquidity proportions with one shared exit."""
import argparse
import re

if __package__:
    from .generate import Image
else:
    from generate import Image

# Stack notation has the top first. One dynamic return address and one bonus word
# let both entry points share these exact bytes, including the overflow checks.
#
# [x, y, n, d, bonus, ret] => [b, a, x, y, n, d, bonus, ret]
# where a and b are the reduced products n*x and n*y.
PRODUCTS = "DUP1 DUP4 MUL DUP3 DUP5 MUL"
# => [d, bonus > u, b, a, x, y, n, ret, u, v]
# where u = (a/d + bonus) mod 2^256, v = b/d.
QUOTIENTS = """
    DUP7 DUP7 DUP4 DIV ADD DUP1 SWAP8 GT
    DUP7 DUP3 DIV SWAP9 SWAP7
"""
# => [bad, ret, u, v]. All five checks share a single branch.
GUARD = """
    ISZERO OR SWAP4 DUP6 DUP1 ISZERO SWAP3 DIV XOR OR
    SWAP4 SWAP1 DIV XOR OR OR
"""


def emit(image, *, reject="reject", label="proportion"):
    """Enter with [x,y,n,d,bonus,ret,...], return at ret with [n*x/d+bonus,n*y/d,...]."""
    image.emit(f"{label}: DEST {PRODUCTS} {QUOTIENTS} {GUARD} @{reject} JUMPI JUMP")


def binding(namespace, labels, *, reject="reject", label="proportion"):
    """Bind the checker to the final image. Callers prove their own return JUMPDESTs."""
    if not re.fullmatch(r"FormalEVM(?:\.[A-Za-z][A-Za-z0-9_]*)+", namespace):
        raise ValueError("expected a FormalEVM module namespace")
    pc, bad = labels[label], labels[reject]
    if any(type(n) is not int or not 0 <= n < 24576 for n in (pc, bad)):
        raise ValueError("invalid proportion block location")
    return f"""import FormalEVM.Exchange.Proportion
import {namespace}.Code

namespace {namespace}
open FormalEVM
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

theorem proportionChecked : Exchange.Proportion.check code {pc} {bad} = true := by decide +kernel

end {namespace}
"""


def sample():
    """Harness for calldata [x,y,n,d,bonus]. A stack sentinel checks frame preservation."""
    image = Image()
    image.emit("42 @reply 128 LOAD 96 LOAD 64 LOAD 32 LOAD 0 LOAD")
    emit(image)
    image.emit("reply: DEST 0 STORE 32 STORE 42 XOR @reject JUMPI 64 0 RETURN")
    image.emit("reject: DEST 0 0 REVERT")
    return image.link(), image.labels


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    code, labels = sample()
    print(code.hex())
    print(labels)
