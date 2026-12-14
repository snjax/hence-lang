"""Exercise --peer-package with an explicit scalar trust policy and fresh replay.

Run with the solver environment's Python and --trust z3 or --trust cvc5 to
check a non-linear invariant. --trust native uses only Lean native evaluation.
Add --controls for tampering checks which require additional full replays.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from test_fem import ROOT, run
from test_library_forward import FIRST


def inputs(work, mode):
    if mode == "native":
        return ROOT / "examples/static/Limits.fem", ROOT / "examples/static/LimitsView.fem"
    peer, client = work / "Matching.fem", work / "Quotes.fem"
    # Keep the non-linear allocation update even though only the views are exposed.
    source = (ROOT / "examples/auto/Matching.fem").read_text().rstrip()
    peer.write_text(source.removesuffix("}") + """  external view current() = score
  external view room() = 2500 - score
}
""")
    client.write_text("""contract Quotes {
  external view room() via Matching certified
  external view current() via Matching certified
}
""")
    return peer, client


def receipt(mode, server, out):
    report = json.loads((out / "trust.json").read_text())
    rows = report["additional"]
    providers = {"native_decide"} if mode == "native" else {"native_decide", mode}
    if (report["policy"] != mode or report["theorem"] != "FormalEVM.Request.delivered"
            or json.loads((out / "assumptions.json").read_text())["verification"] != mode
            or report["sourceProofSHA256"] != hashlib.sha256((out / "Certificate.lean").read_bytes()).hexdigest()
            or {r["provider"] for r in rows} != providers
            or any(not r["name"].startswith("FormalEVM.Generated.") for r in rows)):
        raise AssertionError(report)
    # Elaboration changes internal numeric suffixes. Check actual theorem
    # statements and SMT inputs, including multiplicity.
    def dependencies(entries):
        return Counter((r["provider"], r["claim"], r.get("query")) for r in entries)

    parent = json.loads((server / "trust.json").read_text())
    if dependencies(rows) != dependencies(parent["additional"]):
        raise AssertionError("Linked theorem did not use exactly the regenerated peer facts")
    for r in rows:
        if r["provider"] == mode and (r["result"] != "unsat" or "(* " not in r["query"]
                or r["sha256"] != hashlib.sha256(r["query"].encode()).hexdigest()):
            raise AssertionError(r)
    print(f"{mode} linked theorem uses {len(rows)} peer dependencies", flush=True)


def tamper(package, mode):
    path = package / "trust.json"
    report = json.loads(path.read_text())
    provider = "native_decide" if mode == "native" else mode
    rows = report["additional"]
    rows.remove(next(r for r in rows if r["provider"] == provider))
    path.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


def check(work, mode, peer, client, server, out, *, controls):
    receipt(mode, server, out)
    opts = ("--at", FIRST, "--peer", peer, "--peer-package", server)
    valid = (*opts, "--trust", mode)
    run(work, "verify", client, out, *valid, contains="Linked trusted facts")
    run(work, "verify", client, out, *opts, success=False, contains="strict scalar package")
    for other in ("native", "z3", "cvc5"):
        if other == mode:
            continue
        wrong = (*opts, "--trust", other)
        run(work, "verify", client, out, *wrong, success=False, contains="--trust does not match")
        refused = work / f"refused-{other}"
        run(work, "build", client, refused, *wrong, success=False, contains="--trust does not match")
        if refused.exists():
            raise AssertionError("Published a client despite a trust mismatch")
    print(f"{mode} replayed and incompatible policies rejected", flush=True)
    if not controls:
        return

    manifest = server / "manifest.json"
    paths = (manifest, server / "trust.json", out / "trust.json")
    saved = [path.read_bytes() for path in paths]
    try:
        tamper(server, mode)
        hashes = json.loads(saved[0])
        hashes["trust.json"] = hashlib.sha256(paths[1].read_bytes()).hexdigest()
        manifest.write_text(json.dumps(hashes, sort_keys=True, indent=2) + "\n")
        run(work, "verify", client, out, *valid, success=False,
            contains="trust report or manifest differs from fresh replay")
        manifest.write_bytes(saved[0])
        paths[1].write_bytes(saved[1])
        tamper(out, mode)
        run(work, "verify", client, out, *valid, success=False,
            contains="client trust.json differs from linked replay")
    finally:
        for path, data in zip(paths, saved):
            path.write_bytes(data)
    if mode != "native":
        # left=right=50 disproves this bound.
        bad = work / "false-bound.fem"
        bad.write_text(peer.read_text().replace("score <= 2500", "score <= 2499"))
        invalid = work / "invalid"
        run(work, "build", bad, invalid, "--trust", mode, success=False,
            contains="did not establish unsat")
        if invalid.exists():
            raise AssertionError("Accepted the false invariant")
    print(f"{mode} rejected forged peer and client trust records", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trust", choices=("native", "z3", "cvc5"), required=True)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        work = Path(temp)
        peer, client = inputs(work, args.trust)
        out, server = work / "linked", work / "approved"
        run(work, "build", peer, server, "--trust", args.trust, contains="Verified")
        run(work, "build", client, out, "--at", FIRST, "--peer", peer,
            "--peer-package", server, "--trust", args.trust, contains="Linked trusted facts")
        check(work, args.trust, peer, client, server, out, controls=args.controls)


if __name__ == "__main__":
    main()
