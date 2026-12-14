"""DSL edits and malformed log blocks, including multi-word payload boundaries."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from property_proof import prove
from test_auto import ALLOWED, ROOT, WORK, auto, checked_image, creation, generate, parse, sample


# A different API, topic order and arity. The second emission begins at
# byte 256. The getter for 'high' must still read the entry state.
WIDE = b"""
contract Auction {
  state high: Nat
  event Receipt(Nat, Nat, Nat, Nat, Nat, Nat, Nat, Nat)
  event Bid(indexed Nat, Nat, indexed address)
  external raise(value: Nat) {
    require high < value
    emit Receipt(1, 2, 3, 4, 5, 6, 7, value)
    high = value
    emit Bid(value, high, msg.sender)
    return value
  }
}
"""
SMALL = b"""
contract Votes {
  state active: Nat
  event Vote(Nat, indexed Nat)
  external record() {
    emit Vote(42, 77)
  }
}
"""


def replay(folder, raw, *, change=None):
    folder.mkdir()
    data = parse(raw)
    auto.prepare(folder, raw, data)
    image = checked_image(folder, data)
    if change:
        tag, = data["eventTags"]
        a, b = {
            "signature": (tag.to_bytes(32, "big"), (tag ^ 1).to_bytes(32, "big")),
            "topic_count": (bytes.fromhex("60205fa2"), bytes.fromhex("60205fa1")),
            "offset": (bytes.fromhex("60205fa2"), bytes.fromhex("602059a2")),
            "order": (bytes.fromhex("604d602a"), bytes.fromhex("602a604d")),
        }[change]
        assert image.runtime.count(a) == 1, image.runtime.hex()
        image.runtime = image.runtime.replace(a, b)
    # Rebuild the initcode as well. The negative controls must reach Lean.
    boot = dict(slots=list(image.slots), initial=[])
    init = creation(boot, image.slots, image.runtime, reject=image.reject)
    proof = folder / "AutoProof.lean"
    proof.write_text("\n".join(generate(raw, data, image, init)) + "\n")
    check = subprocess.run(["lake", "env", "lean", "--trust=0", str(proof)],
                           cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = check.stdout.strip()
    if change:
        reason = "omega could not prove" if change == "order" else "eventBlock"
        assert check.returncode == 1 and reason in report, report
    else:
        assert check.returncode == 0, report
        assert report.startswith("'FormalEVM.Generated.verified' depends on axioms: ["), report
        assert set(report.split("[")[1].removesuffix("]").split(", ")) <= ALLOWED, report
    print(folder.name, "rejected by Lean" if change else "verified", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="bind the property to all bytecode histories")
    linked = parser.parse_args().linked
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        replay(base / "small", SMALL)
        for fault in ("signature", "topic_count", "offset", "order"):
            replay(base / fault, SMALL, change=fault)
        replay(base / "registration", sample("Registration"))
        pkg = None
        if linked:
            source = base / "Auction.fem"
            source.write_bytes(WIDE)
            pkg = auto.build(source, base / "wide")
        else:
            replay(base / "wide", WIDE)
        prove(WIDE, b"high", package=pkg)
