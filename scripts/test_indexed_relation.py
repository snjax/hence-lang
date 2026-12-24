"""Exercise the model certificate on two unrelated sources and corrupt the request and IR."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
import indexed_relation as ir
from test_hence import ROOT, run

REGISTRY = b"""contract Registry {
  entity Client(owner: address) { credit: UInt }
  relation rate(Client, Client): UInt
  external view price(account: Client, asset: Client) = rate(account, asset)
  external offer(asset: Client, value: UInt) {
    let source = Client(msg.sender)
    rate(source, asset) = value
    return true
  }
}
"""


def exercise(folder):
    source = folder / "Registry.hence"
    proof = folder / "Certificate.lean"
    source.write_bytes(REGISTRY)
    parsed = auto.checker.parse(REGISTRY)
    assert auto.frontend(REGISTRY, {"raw": REGISTRY, "parsed": parsed}) is parsed
    for check, why in (
            (lambda: auto.prepare(folder, REGISTRY, parsed, pack=True), "unpinned linear router"),
            (lambda: auto.checker.checked_image(folder, parsed), "binary relation bytecode"),
            (lambda: auto.checker.linked_evidence(folder, REGISTRY, parsed, None), "binary relation bytecode"),
            (lambda: auto.checker.audit(folder, REGISTRY, parsed, gas=True), "unexpected package contents"),
            (lambda: auto.checker.audit(folder, REGISTRY, parsed, cover=True), "unexpected package contents")):
        try:
            check()
        except ValueError as exc:
            assert why in str(exc)
        else:
            raise AssertionError("accepted an indexed relation as a scalar package")
    claim = ("prove", source, "--indexed-relation", "rate")
    run(folder, *claim, "--capacity", "2", "--out", proof, contains="Storage representation only")
    saved = proof.read_bytes()
    replay = (*claim, "--check", "--out", proof)
    run(folder, *replay, "--capacity", "2", contains="Verified existing indexed relation")
    run(folder, *replay, "--capacity", "3", success=False, contains="proof differs")
    run(folder, "prove", source, "--indexed-relation", "wrong", success=False, contains="named binary relation")
    for n in (0, -1, ir.MAX_CAPACITY + 1):
        run(folder, *claim, "--capacity", str(n), success=False, contains="capacity must be")
    run(folder, *claim, "--package", folder, success=False, contains="without assumptions or package")
    run(folder, "prove", source, "--constant", "1", "--capacity", "2",
        success=False, contains="--capacity requires")
    source.write_bytes(REGISTRY.replace(b"rate(source, asset)", b"rate(asset, source)"))
    run(folder, *replay, "--capacity", "2", success=False, contains="proof differs")
    source.write_bytes(REGISTRY)
    marker = folder / "executed"
    proof.write_bytes(saved + f'#eval IO.FS.writeFile "{marker}" "unsafe"\n'.encode())
    run(folder, *replay, "--capacity", "2", success=False, contains="proof differs")
    assert not marker.exists()
    for value, why in ((b"value\n    rate(asset, source) = value", "at most one indexed pair"),
                       (b"value + 1", "omega")):
        source.write_bytes(REGISTRY.replace(b"= value", b"= " + value))
        run(folder, *claim, success=False, contains=why)
    print("Registry checked. Rejected substitutions, out-of-range counts, unbounded and multi-pair writes", flush=True)

    token = ROOT / "examples/fixed/Token.hence"
    cert = folder / "Token.lean"
    token_claim = ("prove", token, "--indexed-relation", "limit", "--out", cert, "--trust", "native")
    run(folder, *token_claim, contains=str(ir.MAX_CAPACITY))
    run(folder, *token_claim, "--check", contains="Verified existing indexed relation")
    report = folder / "Token.lean.trust.json"
    data = json.loads(report.read_text())
    assert data["additional"]
    data["additional"] = []
    report.write_text(json.dumps(data))
    run(folder, *token_claim, "--check", success=False, contains="trust report differs")
    print("Six-method Token checked with native policy and complete evidence", flush=True)


def negative_ir():
    module = (ROOT / "Hence/IR/Auto/Relation.lean").read_text()
    for old, new in (("(2^95 + i) * 2^160", "(2^95 + i) * 2^159"),
                     ("2^240 + y", "2^160 + y"),
                     ("(index y) (m top + 1)", "(index y) (m top)")):
        assert module.count(old) == 1
        result = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], cwd=ROOT,
                                input=module.replace(old, new), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        assert result.returncode and any(x in result.stdout for x in ("unsolved goals", "omega could not prove")), result.stdout
    print("Rejected aliasing address bits, overlapping fields and a non-fresh counterparty ID", flush=True)


if __name__ == "__main__":
    negative_ir()
    with TemporaryDirectory() as folder:
        exercise(Path(folder))
