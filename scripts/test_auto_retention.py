"""Check automatic upgrade policies on independently replayed source and code."""
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_upgrade import assemble, certify
import lake_build
from test_auto_address_upgrade import ROOT, WORK, compile_source
from test_auto_parameter_upgrade import ORDINARY, GUARDIAN, BOTH


def reject(before, after, text, *markers):
    try:
        certify(before, after, text, keep_behavior=True)
    except SystemExit as exc:
        report = str(exc)
        assert all(marker in report for marker in markers), report
        return
    raise AssertionError("accepted a weaker upgrade")


def test_versions(base):
    old = compile_source(base / "first", ORDINARY)
    new = compile_source(base / "second", GUARDIAN, old.slots)
    extended = compile_source(base / "extended", BOTH, new.slots)
    for a, b in [(old, new), (new, old), (new, extended)]:
        proof = assemble(a, b, keep_behavior=True)
        certify(a, b, proof, keep_behavior=True)
        print("Verified retention across", a.introduction, b.introduction, flush=True)

    # Keep both byte images and the upgrade theorem intact. The external
    # request must reject a weaker fact even if it has the requested name.
    proof = assemble(old, new, keep_behavior=True)
    for version in ("Earlier", "Later"):
        prefix, ns, body = proof.partition(f"namespace Hence.{version}\n")
        assert ns
        body = body.replace("theorem determined :", "theorem original :", 1).replace(
            "end UniqueState", "theorem determined : True := True.intro\nend UniqueState", 1)
        reject(old, new, prefix + ns + body,
               "Request.lean:", version + ".UniqueState.determined", "mismatch")
        print("Rejected unrelated uniqueness theorem for", version, flush=True)

    # A real ABI certificate and a compatible layout still cannot discharge
    # the independent request for a behavior certificate.
    weak = assemble(old, new, keep_abi=True)
    certify(old, new, weak, keep_abi=True)
    reject(old, new, weak, "Request.lean:", "AutoUpgrade.verified", "mismatch")
    print("Rejected an ABI certificate delivered as a behavior proof", flush=True)

    # Both query implementations compile to valid code with the same ABI.
    changed = ORDINARY.replace(b"owner() = admin", b"owner() = msg.sender")
    other = compile_source(base / "changed", changed, old.slots)
    assert old.abi == other.abi and old.runtime != other.runtime
    certify(old, other, assemble(old, other, keep_abi=True), keep_abi=True)
    reject(old, other, assemble(old, other, keep_behavior=True),
           "Certificate.lean:", "Retention.behavior", "false")
    print("Accepted a changed view for ABI only and rejected it for behavior", flush=True)


def main():
    lake_build.build("Hence.IR.Auto.Retention", "Hence.DSL.Conservation")
    lake_build.run(ROOT, "env", "lean", "--trust=0", "scripts/TestRetention.lean", check=True)
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        test_versions(Path(tmp))


if __name__ == "__main__":
    main()
