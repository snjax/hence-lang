"""Exercise publication, closed dependencies, the guarded fallback and mutations."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PEERS = ROOT / "examples/fixed/PublishBatch.peers.json"


def fem(action, name, directory, engine="cei", peers=None, reject=None):
    args = [sys.executable, "scripts/fem.py", action, f"examples/fixed/{name}.lean",
            directory, "--engine", engine, "--trust", "native"]
    if peers:
        args.extend(("--closed-peers", peers))
    if not reject:
        subprocess.run(args, cwd=ROOT, check=True)
        return
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode or reject not in result.stdout:
        raise AssertionError(result.stdout)
    print(f"Rejected {name} as expected ({reject})", flush=True)


def mutations(directory):
    # Reuse the actual compiler witness. Check the failing predicate in Lean,
    # independently of the package replay's byte-for-byte comparison.
    src = (directory / "Certificate.lean").read_text()
    defs = "\n".join(s for s in src.splitlines() if s.startswith(
        ("def code :", "def router :", "def callTraces :")))
    runtime = bytes.fromhex((directory / "runtime.hex").read_text())
    store = runtime.index(bytes.fromhex("600155")) + 1
    check = f"""import FormalEVM.IR.Auto.Remote.Publication
import FormalEVM.World.WriteSet
namespace FormalEVM.PublicationTest
open EVM IR IR.Auto IR.Auto.FrameProof
set_option maxRecDepth 64000
{defs}
def pathOK (c : Bytes) := callTraces.all fun t =>
  Remote.Publication.check [] c router (jumpdests c) 739691914 36 t
def frameOK (c : Bytes) := World.Execution.WriteSet.valid c ⟨[1],jumpdests c,2*c.length⟩
example : pathOK code = true := by native_decide
example : pathOK (code.set (code.length-1) 0x55) = false := by native_decide
example : frameOK code = true := by native_decide
example : frameOK (code.set {store} 2) = false := by native_decide
end FormalEVM.PublicationTest
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], check=True, input=check, text=True, cwd=ROOT)


def run(root, anvil):
    for name in ("Settlement", "PublishPair", "PublishBatch", "BatchPay", "OracleCache"):
        directory = root / name
        peers = PEERS if name == "PublishBatch" else None
        fem("build", name, directory, peers=peers)
        fem("verify", name, directory, peers=peers)
        report = json.loads((directory / "assumptions.json").read_text())
        assert "Delivery ∧ PrefixDelivery" in (directory / "Request.lean").read_text()
        assert report["stableLocalReads"] == {"OracleCache": ["asset"],
                                               "PublishBatch": ["serviceAddress"]}.get(name, [])
        assert report["guardedEntry"] == (name in ("BatchPay", "OracleCache"))
        if name in ("BatchPay", "OracleCache"):
            assert report["totality"] == "Timed.TotalWithPeers"
        else:
            assert report["profile"] == "publication"
            assert report["peer"] == ("closed" if peers else "abi-only")
    token = root / "Token"
    fem("build", "Token", token)
    fem("verify", "Token", token)
    assert "Delivery ∧ LocalDelivery" in (token / "Request.lean").read_text()
    report = json.loads((token / "assumptions.json").read_text())
    assert not report["guardedEntry"] and report["noReentry"]
    assert report["transient"] == "zero-writes-only"
    subprocess.run(["lake", "env", "lean", "tests/Reentry.lean"], cwd=ROOT, check=True)
    mutations(root / "Settlement")
    path = root / "OracleCache" / "Expected.lean"
    path.write_text(path.read_text().replace('["asset"]', '["stored"]'))
    fem("verify", "OracleCache", path.parent, reject="Expected.lean differs")
    unsafe = json.loads(PEERS.read_text())
    unsafe["code"]["1024"] = "5f5f5f5f5f335af100"  # CALLER as the next destination
    bad = root / "dynamic.json"
    bad.write_text(json.dumps(unsafe))
    fem("build", "PublishBatch", root / "unsafe", peers=bad, reject="Direct.graph code peers = true")
    if anvil:
        fem("build", "Settlement", root / "guard", engine="fixed")
        fem("build", "PublishPair", root / "guard-pair", engine="fixed")
        subprocess.run([sys.executable, "scripts/test_publication_anvil.py",
                        root / "PublishPair", root / "Settlement", root / "guard", root / "PublishBatch",
                        token, root / "guard-pair"],
                       cwd=ROOT, check=True)
    path = root / "Settlement" / "Expected.lean"
    path.write_text(path.read_text().replace("World.Execution.WriteSet.Confined pinnedRuntime [1]", "True"))
    fem("verify", "Settlement", path.parent, reject="Expected.lean differs")
    print("Publication, common views, closed peers, guarded fallback and negative cases checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder), parser.parse_args().anvil)
