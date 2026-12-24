"""Build a certified multi-view client and account for its actual peer dependencies."""
from collections import Counter
import hashlib
import json
import subprocess
import sys

from release import ROOT

FIRST = "0x5fbdb2315678afecb367f032d93f642f64180aa3"


def inputs(work, mode):
    if mode == "native":
        return ROOT / "examples/static/Limits.hence", ROOT / "examples/static/LimitsView.hence"
    peer, client = work / "Matching.hence", work / "Quotes.hence"
    # Keep the non-linear allocation update even though only the views are exposed.
    source = (ROOT / "examples/auto/Matching.hence").read_text().rstrip()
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
    if (report["policy"] != mode or report["theorem"] != "Hence.Request.delivered"
            or json.loads((out / "assumptions.json").read_text())["verification"] != mode
            or report["sourceProofSHA256"] != hashlib.sha256((out / "Certificate.lean").read_bytes()).hexdigest()
            or {r["provider"] for r in rows} != providers
            or any(not r["name"].startswith("Hence.Generated.") for r in rows)):
        raise ValueError("inconsistent linked theorem or trust policy")
    # Elaboration changes internal numeric suffixes. Check actual theorem
    # statements and SMT inputs, including multiplicity.
    def dependencies(entries):
        return Counter((r["provider"], r["claim"], r.get("query")) for r in entries)

    parent = json.loads((server / "trust.json").read_text())
    if dependencies(rows) != dependencies(parent["additional"]):
        raise ValueError("Linked theorem did not use exactly the regenerated peer facts")
    for r in rows:
        if r["provider"] == mode and (r["result"] != "unsat" or "(* " not in r["query"]
                or r["sha256"] != hashlib.sha256(r["query"].encode()).hexdigest()):
            raise ValueError("expected a nonlinear solver proof by refutation")
    print(f"{mode} linked theorem uses {len(rows)} peer dependencies", flush=True)
    return {"policy": mode, "theorem": report["theorem"],
            "facts": dict(Counter(row["provider"] for row in rows))}


def tamper(package, mode):
    path = package / "trust.json"
    report = json.loads(path.read_text())
    provider = "native_decide" if mode == "native" else mode
    rows = report["additional"]
    rows.remove(next(r for r in rows if r["provider"] == provider))
    path.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


def certified(work, mode):
    """Use the release checkout's CLI and replay from both independent source files."""
    if mode not in ("z3", "cvc5"):
        raise ValueError("certified release example requires an SMT solver")
    work = work.absolute()
    peer, client = inputs(work, mode)
    server, out = work / "approved", work / "linked"
    tool = [sys.executable, "-B", ROOT / "scripts/hence_alpha.py"]
    subprocess.run([*tool, "build", peer, server, "--trust", mode], cwd=work, check=True)
    args = [client, out, "--at", FIRST, "--peer", peer, "--peer-package", server, "--trust", mode]
    for action in ("build", "verify"):
        # The client verifier also re-audits the peer package from its source.
        subprocess.run([*tool, action, *args], cwd=work, check=True)
    summary = receipt(mode, server, out)
    conditions = json.loads((out / "assumptions.json").read_bytes())
    actual = bytes.fromhex((server / "runtime.hex").read_text().strip().removeprefix("0x"))
    if (conditions["peerRuntimeSha256"] != hashlib.sha256(actual).hexdigest()
            or conditions["target"] != FIRST or conditions["runtimeCodeCheck"] is not False
            or not conditions["assumptions"]):
        raise ValueError("missing or mismatched preconditions for certified peer")
    for name in ("abi.json", "creation.hex", "runtime.hex"):
        if (out / ("peer-" + name)).read_bytes() != (server / name).read_bytes():
            raise ValueError(f"linked peer differs at {name}")
    # Deleting a used solver fact must be detected by linked proof replay.
    path = out / "trust.json"
    saved = path.read_bytes()
    try:
        tamper(out, mode)
        result = subprocess.run([*tool, "verify", *args], cwd=work, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode <= 0 or "client trust.json differs from linked replay" not in result.stdout:
            raise ValueError(f"missing linked trust rejection\n{result.stdout}")
    finally:
        path.write_bytes(saved)
    print(f"Rejected removal of a used {mode} fact from the client receipt", flush=True)
    return dict(summary, peer=server.name, client=out.name, sources=[peer.name, client.name],
                report="linked/trust.json", conditions=conditions)
