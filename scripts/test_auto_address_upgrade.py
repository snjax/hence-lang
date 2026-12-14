"""Storage compatibility includes address fields, their type and every bit of their value."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto_upgrade
from test_auto import ALLOWED, ROOT, WORK, auto, parse


def compile_source(folder, raw, pinned=None):
    parsed = parse(raw)
    folder.mkdir()
    auto.prepare(folder, raw, parsed, pinned=pinned)
    check = auto_upgrade.checker
    init, rt, proof, _ = check.evidence(folder, raw, parsed, create=True)
    slots = check.checked_image(folder, parsed).slots
    return auto_upgrade.Artifact(raw, parsed["abi"], init, rt, proof.decode(), slots,
                                 auto.auto_parameter.batch(parsed))


def exercise(base):
    before = compile_source(base / "before", b"""
contract Original {
  state admin: address
  constructor() { admin = msg.sender }
  external view current() = admin
}
""")
    for label, fields, expected in (
        ("extend", "state ticks: Nat state backup, admin: address", None),
        ("move", "state backup, admin: address", "omega could not prove"),
        ("retype", "state admin: Nat", "false"),
        ("drop", "state backup: address", "false"),
    ):
        read = "backup" if label == "drop" else "admin"
        source = f"contract Candidate {{ {fields} external view current() = {read} }}"
        after = compile_source(base / label, source.encode(), before.slots if not expected else None)
        if not expected:
            assert after.slots["admin"] == before.slots["admin"]
        verify(base, label, before, after, expected)


def verify(base, label, before, after, expected=None):
    text = auto_upgrade.assemble(before, after)
    proof = base / f"{label}.lean"
    proof.write_text(text + "\n#print axioms FormalEVM.AutoUpgrade.verified\n")
    p = subprocess.run(["lake", "env", "lean", "--trust=0", str(proof)],
                       cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = p.stdout.strip()
    if not expected:
        assert not p.returncode, report
        report = report.splitlines()[-1]
        assert report.startswith("'FormalEVM.AutoUpgrade.verified' depends on axioms: ["), report
        assert set(report.split("[")[1].removesuffix("]").split(", ")) <= ALLOWED, report
    else:
        start = text[:text.index("theorem compatible")].count("\n") + 1
        assert p.returncode == 1 and expected in report, report
        # Both generated deployments passed, the incompatibility belongs to the upgrade.
        assert int(report.split(".lean:", 1)[1].split(":")[0]) >= start, report
    print(label, "rejected by Lean" if expected else "verified", flush=True)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    auto_upgrade.checker.run(ROOT, "build", "FormalEVM.IR.Auto.Version")
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp))
