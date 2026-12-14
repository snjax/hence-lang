"""End-to-end replay and kernel rejection controls for scripts/bundle.py."""
import json
from pathlib import Path
import re
import subprocess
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
    lines.append("end FormalEVM.GeneratedBundle")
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


def main():
    bundle.build()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        path, out = fixture(folder), folder / "package"
        config = bundle.generate(path, out)
        assert config["items"][1]["address"] == SECOND
        assert len(config["links"]) == 3
        assert bundle.generate(path, out, check=True) == config
        print("Generated, regenerated and replayed all three CALL modes")
        file = out / "Leaf.runtime.hex"
        file.write_text("01\n")
        try:
            bundle.generate(path, out, check=True)
        except ValueError as exc:
            assert "Output mismatch for Leaf.runtime.hex" in str(exc)
        else:
            raise AssertionError("Changed output was accepted")
        rejection_controls(config, folder)


if __name__ == "__main__":
    main()
