"""Optional Lean regression for an incorrect direction bit in a linked V1.

Change the runtime, the matching initializer and the local proof hints
together. Each path must still elaborate. The first error must be the
composition of that path with the reverse-direction reserve specification.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from link import compile_images
import link_proof as lp


def regression(folder, target, boundary, caller, join):
    source = (lp.ROOT / "examples/pools/V1.hence").read_text()
    link = lp.Link.parse(source)
    if link.mask != 1 or not (link.a & link.b & 2):
        raise ValueError("expected a unique low bit and a shared next bit")
    images = compile_images(link)
    mask_offset = link.pc(boundary) - 1
    for key in link.images[:2]:
        code = bytearray(images[key])
        pos = mask_offset + len(code) - len(images[link.images[1]])
        if code[pos-1:pos+2] != bytes([0x60, 1, 0x16]):
            raise ValueError(f"expected PUSH1 1 AND at {pos-1} in {key}")
        code[pos] = 2
        images[key] = bytes(code)

    generate = lp.mask_branch

    def wrong_hint(text, request, part):
        if part != target:
            return generate(text, request, part)
        with patch.object(lp.Link, "mask", 2):
            return generate(text, request, part)

    with patch.object(lp, "mask_branch", wrong_hint):
        lp.proof(folder, source, images)
    lp.run(folder, "build", f"PoolLink.V1.{target}")

    path = f"PoolLink/V1/{caller}.lean"
    lines = (folder / path).read_text().splitlines()
    [line] = [i for i, text in enumerate(lines, 1) if join in text]
    try:
        lp.run(folder, "build", f"PoolLink.V1.{caller}")
    except SystemExit as error:
        first = next((s for s in str(error).splitlines() if s.startswith("error:")), "")
        if first.startswith(f"error: {path}:{line}:") and "Application type mismatch" in first:
            print(f"{target} verified, {caller} rejected the wrong branch at line {line}")
            return
        raise
    raise ValueError(f"{caller} accepted the incorrect direction mask")


if __name__ == "__main__":
    lp.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=lp.WORK) as temp:
        regression(Path(temp), "QuotePaths", 475, "Quote", "Storage.join half (reverse ")
        regression(Path(temp), "CommitPaths", 740, "CommitMath", "Storage.join h (rev ")
