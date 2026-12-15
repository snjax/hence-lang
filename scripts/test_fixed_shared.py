"""Test library calls in complete Fixed deployments, including independent replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json

import fixed_views as views

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/fixed/Schedule.lean"


def main(linked):
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source, out = tmp / EXAMPLE.name, tmp / "image"
        program = EXAMPLE.read_text()
        source.write_text(program)
        weighted = dict(expected_calls=100, call_weights={"freeze":70})
        built = views.run("build", source, out, **weighted)
        assert views.run("verify", source, out) == built
        assert {row["name"] for row in json.loads(built["abi.json"]) if row["type"] == "function"} == {
            "current", "schedule", "freeze"}
        # The alias is a source-level binding. It must introduce no extra slots or instructions.
        inline = program.replace("  let price := ramp s.initial s.target s.started s.deadline msg.time\n", "")
        inline = inline.replace("← price", "← ramp s.initial s.target s.started s.deadline msg.time")
        assert inline != program and "← price" not in inline
        files = views.generate_package("build", source, out, None, inline, **weighted)
        for name in ("creation.hex", "runtime.hex", "abi.json"):
            assert files[name] == built[name], name
        for name in ("runtime.hex", "creation.hex"):
            f = out / name
            raw = built[name]
            f.write_text(("00" if raw[:2] != "00" else "01") + raw[2:])
            try:
                views.generate_package("verify", source, out, None, program)
            except ValueError as err:
                assert "unrecognized runtime" in str(err) or "differs from local compilation" in str(err)
            else:
                raise AssertionError("accepted different " + name)
            f.write_text(raw)
        if linked:
            alt = tmp / "Auction.lean"
            alt.write_text(program.replace("contract Schedule ", "contract Auction ")
                           .replace("initial, target, started, deadline", "deadline, started, initial, target")
                           .replace("Scheduled(", "Updated(").replace("3600", "600")
                           .replace("freeze()", "stopNow()"))
            variant = views.run("build", alt, tmp / "second")
            assert variant["runtime.hex"] != built["runtime.hex"]
            assert '"Updated"' in variant["abi.json"]
            source.write_text(program.replace("s.started ≤ s.deadline", "s.started < s.deadline"))
            try:
                views.run("build", source, tmp / "invalid")
            except (SystemExit, RuntimeError) as exc:
                msg = str(exc)
                if not ("omega" in msg or "unsolved goals" in msg) or "timeout" in msg:
                    raise
            else:
                raise AssertionError("accepted an invariant false in the initial state")
            assert not (tmp / "invalid").exists()
        print("Fixed shared arithmetic, byte identity, weighted replay and negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    main(parser.parse_args().linked)
