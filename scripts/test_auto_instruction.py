"""Check shared opcode, dispatch and error proofs against compiled Auto images."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_instruction
from segments import boundaries
from test_auto import WORK, auto, sample, trial
from test_auto_leaf import benchmark
import verify_auto as check


POOL = b"""contract Pool {
  state free: Nat
  error Limit(Nat)
  constructor() { free = 4096 }
  external take(n: Nat) {
    require n <= free else Limit(n)
    require 0 < n else Limit(n)
    free -= n
  }
  external reserve(n: Nat, cap: Nat) {
    require n <= free else Limit(n)
    require n <= cap else Limit(n)
    free -= n
  }
}
"""


def exercise(root):
    marker = (auto_instruction.IMPORT + "\n").encode()
    first = None
    for index, raw in enumerate([POOL, POOL.replace(b"Limit", b"Unavailable").replace(b"4096", b"1500")]):
        folder = root / str(index)
        folder.mkdir()
        parsed = check.parse(raw)
        auto.prepare(folder, raw, parsed)
        cert = check.audit(folder, raw, parsed, create=True, gas=True)
        proof = cert[2]
        assert marker in proof and b"Region.op35" in proof
        assert proof.count(b"theorem destinations :") == 1
        assert proof.count(b"theorem encoder") == 1 and proof.count(b"Auto.typedCosted") == 4
        assert check.evidence(folder, raw, parsed) == cert
        if first is not None:
            assert cert[0] != first[0] and cert[1] != first[1]
            (folder / "AutoProof.lean").write_bytes(first[2])
            try:
                check.evidence(folder, raw, parsed)
            except ValueError as exc:
                assert "proof differs" in str(exc)
            else:
                raise AssertionError("accepted a stale certificate")
        first = cert

    # Exercise PUSH14 in the precondition with instruction sharing enabled.
    wide = trial(root / "wide", "112-bit limit", sample("curves/ProductBand"))
    assert any(wide.runtime[pc] == 0x6d for pc in boundaries(wide.runtime) if pc < len(wide.runtime))

    def change(image):
        start = image.starts[0]
        pc = next(pc for pc in boundaries(image.runtime)
                  if start <= pc < len(image.runtime) and image.runtime[pc] == 0x03)
        image.runtime = image.runtime[:pc] + b"\x01" + image.runtime[pc+1:]

    trial(root / "changed", "ADD in place of SUB", POOL, fault=change, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as temp:
        root = Path(temp)
        if args.benchmark:
            for name in ("Reserve", "Redemption"):
                benchmark(root / name, sample(name), switch="instructions")
        else:
            exercise(root)
