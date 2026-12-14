"""Autoprover regression on edited DSL, policy substitutions and false claims."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from property_proof import ROOT, WORK, certify, generate, parse, prove


def rejected(action, expected):
    try:
        action()
    except SystemExit as ex:
        if expected not in str(ex).lower():
            raise AssertionError(str(ex)) from ex
        return
    raise AssertionError("unexpected certificate")


def main(linked):
    product = (ROOT / "examples/auto/Product.fem").read_bytes()
    # The product bound must not be assumed when proving that it cannot drop.
    raw = product.replace(b"invariant 5000000000000 <= x * y", b"")
    assert b"x * y" not in raw and b"997" in raw
    query = b"x * y"
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp)
        package = None
        if linked:
            import auto
            (path / "pool.fem").write_bytes(raw)
            package = auto.build(path / "pool.fem", path / "pool")
        proof = path / "pool.lean"
        prove(raw, query, proof, package)
        data = parse(raw, query)
        assert proof.read_text() == "\n".join(generate(raw, query, data)) + "\n"
        assert "import FormalEVM.IR" not in proof.read_text()
        rejected(lambda: certify(raw, b"y", data["abi"], proof.read_text()), "type mismatch")
        print("Rejected a valid certificate submitted for another formula")
        for src, expr in [(raw, b"y"), (raw.replace(b"997", b"1001"), query)]:
            out = path / "false.lean"
            rejected(lambda: prove(src, expr, out), "omega could not prove")
            assert not out.exists()
        print("Rejected a decreasing reserve and an invalid rate")
        allocation = (ROOT / "examples/auto/Allocation.fem").read_bytes()
        prove(allocation, b"fees")
        prove(allocation, b"reserved + fees")
        ordered = b"""contract Index {
  state high: Nat
  external record(candidate: Nat) {
    require high <= candidate
    high = candidate
  }
}"""
        prove(ordered, b"high")
        rejected(lambda: prove(ordered.replace(b"high <= candidate", b"candidate < high"), b"high"),
                 "omega could not prove")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also compile and prove bytecode histories")
    main(parser.parse_args().linked)
