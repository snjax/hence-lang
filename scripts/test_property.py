"""Autoprover regression on edited DSL, policy substitutions and false claims."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from property_proof import ROOT, WORK, certify, generate, parse, prove


def rejected(action, expected):
    try:
        action()
    except SystemExit as ex:
        if expected not in str(ex).lower():
            raise AssertionError(str(ex)) from ex
        return
    raise AssertionError("unexpected certificate")


def reject_weak_package(action):
    """Simulate bad proof generation after the package and manifest have matched."""
    import verify_auto
    from test_hence import weaken_uniqueness
    evidence = verify_auto.linked_evidence

    def weaker(*args):
        init, rt, proof, manifest = evidence(*args)
        return init, rt, weaken_uniqueness(proof.decode()).encode(), manifest

    with patch.object(verify_auto, "linked_evidence", weaker):
        rejected(action, "generated.uniquestate.determined")
    print("Rejected a linked package with a weaker uniqueness theorem", flush=True)


def directions(tmp, linked):
    raw = (ROOT / "examples/auto/Claim.hence").read_bytes()
    query = b"reserve"
    package = None
    if linked:
        import auto
        package = auto.build(ROOT / "examples/auto/Claim.hence", tmp / "claim")
    output = tmp / "reserve.lean"
    prove(raw, query, output, package, order="nonincreasing")
    abi = parse(raw, query)["abi"]
    if linked:
        reject_weak_package(lambda: certify(raw, query, abi, output.read_text(), package, order="nonincreasing"))
    rejected(lambda: certify(raw, query, abi, output.read_text(), order="constant"), "type mismatch")
    rejected(lambda: prove(raw, query), "omega could not prove")
    total = (ROOT / "examples/auto/formulas/Seats.hence").read_bytes()
    # Establish conservation independently of the redundant invariant.
    total = total.replace(b"invariant total() == capacity", b"")
    assert b"invariant" not in total
    prove(total, b"total()", order="constant")
    bad = total.replace(b"taken += n", b"taken += 1")
    assert bad != total
    rejected(lambda: prove(bad, b"total()", order="constant"), "omega could not prove")
    # A requirement in an inactive branch may not justify a later write.
    conditional = b"""contract Max {
  state peak: Nat
  external record(n: Nat, checkIt: bool) {
    if checkIt == true { require peak <= n }
    peak = n
  }
}"""
    rejected(lambda: prove(conditional, b"peak"), "omega could not prove")
    print("Rejected the wrong direction, a broken transfer and a skipped precondition")


def main(linked, only_orders=False):
    product = (ROOT / "examples/auto/Product.hence").read_bytes()
    # The product bound must not be assumed when proving that it cannot drop.
    raw = product.replace(b"invariant 5000000000000 <= x * y", b"")
    assert b"x * y" not in raw and b"997" in raw
    query = b"x * y"
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        path = Path(tmp)
        directions(path, linked)
        if only_orders:
            return
        package = None
        if linked:
            import auto
            (path / "pool.hence").write_bytes(raw)
            package = auto.build(path / "pool.hence", path / "pool")
        proof = path / "pool.lean"
        prove(raw, query, proof, package)
        data = parse(raw, query)
        assert proof.read_text() == "\n".join(generate(raw, query, data)) + "\n"
        assert "import Hence.IR" not in proof.read_text()
        rejected(lambda: certify(raw, b"y", data["abi"], proof.read_text()), "type mismatch")
        print("Rejected a valid certificate submitted for another formula")
        for src, expr in [(raw, b"y"), (raw.replace(b"997", b"1001"), query)]:
            out = path / "false.lean"
            rejected(lambda: prove(src, expr, out), "omega could not prove")
            assert not out.exists()
        print("Rejected a decreasing reserve and an invalid rate")
        allocation = (ROOT / "examples/auto/Allocation.hence").read_bytes()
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
    parser.add_argument("--only-orders", action="store_true")
    args = parser.parse_args()
    main(args.linked, args.only_orders)
