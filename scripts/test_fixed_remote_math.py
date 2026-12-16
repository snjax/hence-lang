"""Certify Fixed arithmetic after a peer read and reject a changed multiplier."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_views as compiler
from fixed_fixture import fixed_builds
from test_fixed_remote import BASE, reject_candidate


def certify(source, folder, names, fee):
    package = folder / source.stem
    files = compiler.run("build", source, package, "native")
    compiler.run("verify", source, package, "native")
    assert "Timed.TotalWithPeers " in files["Expected.lean"]
    note = json.loads(files["assumptions.json"])
    assert note["totality"] == "Timed.TotalWithPeers"
    assert note["profile"] == "abi-only" and note["requires"] == "Coverage.SupportedSeries"
    reads = note["staticcalls"]
    assert [r["name"] for r in reads] == names
    for read in reads:
        assert read["method"] == "balanceOf" and read["args"] == ["self"]
        assert read["types"] == ["uint256"] and read["output"] is None
        assert any(op == "mul" and right == ["lit", fee] for op, _, right in read["after"])
    return reads


def main():
    with fixed_builds(), TemporaryDirectory() as tmp:
        folder = Path(tmp)
        source = BASE / "RemoteQuotes.lean"
        reads = certify(source, folder, ["quoteIn", "quoteOut"], 997)

        # Change only the emitter input. The DSL and regenerated claim still say 997.
        after = reads[0]["after"]
        step, = (row for row in after if row == ["mul", ["arg", 0], ["lit", 997]])
        step[2] = ["lit", 995]
        reject_candidate(source, folder / "wrongFee", index=0, after=after)

        other = folder / "AlternateQuotes.lean"
        text = source.read_text().replace("RemoteQuotes", other.stem).replace("997", "995")
        other.write_text(text.replace("quoteIn", "sell").replace("quoteOut", "buy"))
        certify(other, folder, ["sell", "buy"], 995)


if __name__ == "__main__":
    main()
