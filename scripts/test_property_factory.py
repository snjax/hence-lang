"""Constructor arguments are part of source identity but out of scope in observables."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from property_proof import ROOT, WORK, certify, parse, prove
from test_property import rejected


def exercise(folder, linked):
    samples = ROOT / "examples/auto"
    for name, query, order in (("Initial", b"held", "nonincreasing"), ("Treasury", b"funds", "constant")):
        path = samples / (name + ".fem")
        raw = path.read_bytes()
        standalone = folder / (name + ".lean")
        package = None
        if linked:
            import auto
            package = auto.build(path, folder / name)
        prove(raw, query, standalone, package, order=order)
        proof = standalone.read_text()
        assert "import FormalEVM.IR" not in proof and "Factory.Claim" in proof
        if name == "Initial":
            abi = parse(raw, query)["abi"]
            assert any(x["type"] == "constructor" for x in abi)
            rejected(lambda: parse(raw, b"amount"), "invalid observable")
            rejected(lambda: certify(raw, query, abi, proof, order="constant"), "type mismatch")
            rejected(lambda: prove(raw, query), "omega could not prove")
            # Identical methods and ABI, different starting state.
            changed = raw.replace(b"held = amount", b"held = 0")
            assert parse(changed, query)["abi"] == abi
            rejected(lambda: certify(changed, query, abi, proof, order=order), "type mismatch")
            if linked:
                try:
                    certify(changed, query, abi, proof, package, order=order)
                except ValueError as error:
                    assert "source mismatch" in str(error)
                else:
                    raise AssertionError("accepted the previous constructor package")
    print("Constructor properties, declaration scope, changed source and direction checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp), args.linked)
