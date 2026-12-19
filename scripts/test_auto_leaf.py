"""Check shared proofs for Auto returns. --benchmark compares complete replays."""
import argparse
import hashlib
from pathlib import Path
import resource
from tempfile import TemporaryDirectory
import time

import auto_proof
from test_auto import WORK, auto, trial
import verify_auto as check


GRANTS = b"""contract Grants {
  state quote: Nat
  constructor() { quote = 200 }
  external view held() = quote
  external pure baseFee(x: address) = 0
  external pure fee(x: bool) = 500
}
"""


def alter(site, old, new):
    def mutate(image):
        start = image.starts[site]
        pc = image.runtime.index(old, start)
        assert pc - start in (0, 9)
        image.runtime = image.runtime[:pc] + new + image.runtime[pc+len(old):]
    return mutate


def check_edits(root):
    for j, raw in enumerate((GRANTS, GRANTS.replace(b"= 500", b"= 100 * 6"))):
        folder = root / f"version{j}"
        folder.mkdir()
        parsed = check.parse(raw)
        auto.prepare(folder, raw, parsed)
        bundle = check.audit(folder, raw, parsed, create=True, gas=True)
        assert bundle[2].count(b"Leaf.value") == 2 and bundle[2].count(b"Leaf.slot") == 1
        assert check.audit(folder, raw, parsed, gas=True) == bundle
        if j == 0:
            first = bundle
        else:
            assert bundle[0] != first[0] and bundle[1] != first[1]
            (folder / "AutoProof.lean").write_bytes(first[2])
            try:
                check.evidence(folder, raw, parsed)
            except ValueError as error:
                assert "proof differs" in str(error)
            else:
                raise AssertionError("accepted proof of an earlier source version")

    # Both images are changed together before regenerating the proof. The
    # selector and ABI gates must still pass before the leaf proof fails.
    trial(root / "value", "different constant", GRANTS, reject=True,
          fault=alter(2, b"\x61\x01\xf4", b"\x61\x01\xf5"), reason="Application type mismatch")
    second = GRANTS.replace(b"state quote", b"state reserve, quote")
    trial(root / "slot", "different slot", second, reject=True,
          fault=alter(0, b"\x60\x01\x54", b"\x60\x02\x54"), reason="Application type mismatch")


def catalogue(count):
    rows = []
    for j in range(count):
        args = ", ".join(f"x{k}: Nat" for k in range(j % 6))
        rows.append(f"  external pure price{j}({args}) = {j}")
    return ("contract Catalogue {\n" + "\n".join(rows) + "\n}\n").encode()


def cpu():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return children.ru_utime + children.ru_stime


def benchmark(folder, raw, *, switch="leaves"):
    folder.mkdir()
    parsed = check.parse(raw)
    auto.prepare(folder, raw, parsed)
    # Feed the same images and independently parsed source to both
    # certificate templates. Every run elaborates and replays from scratch.
    for enabled in (False, True):
        image = check.checked_image(folder, parsed)
        init = check.literal(folder, "creation.hex", 49152)
        parts = auto_proof.generate(raw, parsed, image, init, **{switch: enabled})
        proof = "\n".join(parts) + "\n"
        (folder / "AutoProof.lean").write_text(proof)
        manifest = {f: hashlib.sha256((folder / f).read_bytes()).hexdigest() for f in check.FILES}
        (folder / "manifest.json").write_bytes(check.obj(manifest))
        start, children = time.monotonic(), cpu()
        check.verify(folder / "source.hence", folder)
        print(f"{folder.name} {switch}={enabled} proof={len(proof.encode())} bytes "
              f"wall={time.monotonic()-start:.2f}s child CPU={cpu()-children:.2f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    parser.add_argument("--methods", type=int, default=24)
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as temp:
        root = Path(temp)
        if args.benchmark:
            source = catalogue(args.methods)
            edited = source.replace(f"= {args.methods-1}\n".encode(), b"= 111\n")
            assert source != edited
            benchmark(root / "base", source)
            benchmark(root / "edit", edited)
        else:
            check_edits(root)
