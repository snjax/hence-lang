"""End-to-end replay and kernel rejection controls for scripts/bundle.py."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import bundle

SENDER = "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266"
FIRST = "0x5fbdb2315678afecb367f032d93f642f64180aa3"
SECOND = "0xe7f1725e7734ce288f8367e1bb143e90bb3f0512"


def fixture(folder):
    # A real cold SSTORE 0 := 7 followed by CODECOPY and RETURN.
    (folder / "init.hex").write_text("60075f55600180600d5f395ff300")
    (folder / "stop.hex").write_text("00")
    (folder / "large.hex").write_text("00" * 256)
    body = bytearray()
    links = []
    for mode, opcode in [("CALL", 0xf1), ("DELEGATECALL", 0xf4), ("STATICCALL", 0xfa)]:
        body.extend([0x5f] * (5 if opcode == 0xf1 else 4))
        links.append(dict(target="Leaf", pc=len(body), kind=mode, fill=True))
        body.extend([0x73, *bytes(20), 0x5a, opcode, 0x50])
    body.append(0)
    (folder / "caller.hex").write_text(body.hex())
    manifest = folder / "input.json"
    manifest.write_text(json.dumps(dict(sender=SENDER, nonce=0, items=[
        dict(name="Leaf", runtime="stop.hex", creation="init.hex", address=FIRST,
             stores=[[0, 7]], paid=75541),
        dict(name="Caller", runtime="caller.hex", links=links),
        dict(name="Wide", runtime="large.hex")
    ])))
    return manifest


def rejection_controls(config, folder):
    # Bypass the manifest validator. Change well-typed theorem statements,
    # and require a separate Lean proof error on *every* altered claim.
    source, _ = bundle.source(config)
    prelude = source.split("theorem certified")[0]
    claims = {
        "address": "[{part0 with target := ⟨55, by decide⟩},part1,part2]",
        "order": "[part1,part0,part2]",
        "byte": "[{part0 with image := [1]},part1,part2]",
        "init": "[{part0 with init := [0]},part1,part2]",
        "budget": "[{part0 with limit := part0.limit-1},part1,part2]",
        "gas": "[{part0 with paid := part0.paid-1},part1,part2]",
        "slot": "[{part0 with post := ({} : EVM.Storage.State).store {} 0 8},part1,part2]",
    }
    lines = prelude.splitlines()
    expected = {}
    for label, plan in claims.items():
        expected[len(lines)+1] = label
        lines.append(f"example : Certified sender 0 {plan} := by certify_bundle")
    for label, link in [("target", "part1 5 .call"), ("pc", "part0 6 .call"),
                        ("opcode", "part0 5 .static")]:
        expected[len(lines)+1] = label
        lines.append(f"example : Binds plan part1 {link} := by bind_bundle")
    for label, parts in [
            ("missing leaf", "[part1,part2]"),
            ("dynamic target", "[{part0 with image := [0x33,0x5a,0xfa]}]"),
            ("unsupported opcode", "[{part0 with image := [0x00,0xf0]}]")]:
        expected[len(lines)+1] = label
        lines.append(f"example : Proof.Bundle.Closed {parts} = true := by decide +kernel")
    lines.append("end Hence.GeneratedBundle")
    path = folder / "Wrong.lean"
    path.write_text("\n".join(lines) + "\n")
    proc = subprocess.run(["lean", "--trust=0", "-j1", path], cwd=bundle.ROOT,
                          env=bundle.environment(folder), capture_output=True, text=True)
    output = proc.stdout + proc.stderr
    errors = set(map(int, re.findall(r"Wrong\.lean:(\d+):\d+: error:", output)))
    if (not proc.returncode or errors != expected.keys() or
            re.search(r"timeout|heartbeat|recursion depth|stack overflow|unknown identifier|type mismatch|unexpected token",
                      output, re.I)):
        raise AssertionError(f"Negative control mismatch {errors} / {expected}\n{output}")
    print("Lean rejected", ", ".join(expected.values()))


def implicit_calls(folder):
    path = folder / "unlisted.json"
    image = folder / "other.hex"
    spec = dict(sender=SENDER, nonce=0, items=[dict(name="Cycle", runtime=image.name)])
    path.write_text(json.dumps(spec))
    # Neither an explicit site nor an acyclic graph is required.
    image.write_text("5f5f5f5f73" + FIRST[2:] + "5afa00")
    cycle = bundle.generate(path, folder / "recursive")
    assert cycle["closed"] and not cycle["links"]
    # A real target survives DUP, POP and JUMPDEST. The direct scan alone
    # cannot prove this. Keep the same Executes conclusion.
    image.write_text("5f5f5f5f73" + FIRST[2:] + "80505b5af400")
    output = folder / "stack"
    stacked = bundle.generate(path, output)
    assert stacked["closed"] and not stacked["links"]
    assert "CallTargets.execute certified closed" in (output / "BundleRequest.lean").read_text()
    assert bundle.generate(path, output, check=True) == stacked
    image.write_text("5f5f5f5f335afa00")
    rejected = folder / "rejected"
    try:
        bundle.generate(path, rejected)
    except ValueError as exc:
        assert "Lean rejected deployment plan" in str(exc) and "CallTargets.closed" in str(exc), str(exc)
        assert not rejected.exists()
    else:
        raise AssertionError("Implicit dynamic call passed as closed")
    path.write_text(json.dumps(spec | dict(closed=False)))
    try:
        bundle.generate(path, rejected, trust="native")
    except ValueError as exc:
        assert "closed runtime coverage" in str(exc)
    else:
        raise AssertionError("A partial plan has no coverage proof to evaluate natively")
    partial = bundle.generate(path, folder / "partial")
    assert not partial["closed"] and "execution assumed" in bundle.scope(partial)
    assert "theorem executes" not in (folder / "partial/BundleRequest.lean").read_text()
    path.write_text(json.dumps(spec | dict(closed=0)))
    try:
        bundle.plan(path)
    except ValueError as exc:
        assert "boolean for closed" in str(exc)
    else:
        raise AssertionError("Non-boolean disabled execution proof")
    print("Proved unlisted self-call, rejected implicit dynamic call, checked explicit partial mode")


def native_controls(path, strict, folder):
    def run(action, output, policy=None, *, failure=None):
        command = [sys.executable, "-B", "scripts/hence_alpha.py", action, path, output, "--engine", "bundle"]
        if policy:
            command.extend(["--trust", policy])
        proc = subprocess.run(command, cwd=bundle.ROOT, capture_output=True, text=True)
        text = proc.stdout + proc.stderr
        if failure:
            assert proc.returncode != 0 and failure in text, text
        else:
            assert proc.returncode == 0 and "native runtime check, see trust.json" in text, text

    native = folder / "native"
    run("build", native, "native")
    run("verify", native, "native")
    sidecar = native / "trust.json"
    report = json.loads(sidecar.read_bytes())
    assert report["theorem"] == "Hence.GeneratedBundle.executes" and report["policy"] == "native"
    assert report["sourceProofSHA256"] == hashlib.sha256((native / "BundleRequest.lean").read_bytes()).hexdigest()
    [fact] = report["additional"]
    assert fact["name"].startswith("Hence.GeneratedBundle.closed._native.native_decide.ax_")
    assert fact["provider"] == "native_decide" and "Bundle.Closed" in fact["claim"]
    run("verify", native, failure="trust policy")
    run("verify", strict, "native", failure="trust policy")
    run("verify", native, "z3", failure="only --trust native")
    fact["claim"] = "True"
    sidecar.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    run("verify", native, "native", failure="Output mismatch for trust.json")
    print("Verified native deployment, rejected policy changes and altered trust report")


def main():
    bundle.build()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        path, out = fixture(folder), folder / "package"
        config = bundle.generate(path, out)
        assert config["closed"] and "theorem executes" in (out / "BundleRequest.lean").read_text()
        assert "Proof.Bundle.Closed plan" in (out / "BundleRequest.lean").read_text()
        assert config["items"][1]["address"] == SECOND
        assert len(config["links"]) == 3
        assert bundle.generate(path, out, check=True) == config
        print("Generated, regenerated and replayed all three CALL modes")
        native_controls(path, out, folder)
        file = out / "Leaf.runtime.hex"
        file.write_text("01\n")
        try:
            bundle.generate(path, out, check=True)
        except ValueError as exc:
            assert "Output mismatch for Leaf.runtime.hex" in str(exc)
        else:
            raise AssertionError("Changed output was accepted")
        rejection_controls(config, folder)
        implicit_calls(folder)


if __name__ == "__main__":
    main()
