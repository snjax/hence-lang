"""Exercise publication, closed dependencies, the guarded fallback and mutations."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PEERS = ROOT / "examples/fixed/PublishBatch.peers.json"
FIXTURES = {"SelfPublish", "SelfCache"}


def hence(action, name, directory, engine=None, peers=None, reject=None, flags=()):
    source = ROOT / ("tests" if name in FIXTURES else "examples/fixed") / f"{name}.lean"
    if name in FIXTURES:
        engine = engine or "fixed"
    args = [sys.executable, "scripts/hence_alpha.py", action, source,
            directory, "--trust", "native", *flags]
    if engine:
        args.extend(("--engine", engine))
    if peers:
        args.extend(("--closed-peers", peers))
    if not reject:
        subprocess.run(args, cwd=ROOT, check=True)
        return
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not result.returncode or reject not in result.stdout:
        raise AssertionError(result.stdout)
    print(f"Rejected {name} as expected ({reject})", flush=True)


def policy_flags(root):
    # Selecting a profile must not turn an unreviewed Lean file into executable
    # input. An explicit Fixed engine is required outside the shipped examples.
    user_source = root / "Settlement.lean"
    user_source.write_bytes((ROOT / "examples/fixed/Settlement.lean").read_bytes())
    for flags in ([], ["--engine", "auto"]):
        command = [sys.executable, "scripts/hence_alpha.py", "explain", user_source, *flags]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        assert result.returncode and "use --engine fixed" in result.stderr
    dest = root / "invalid-options"
    hence("build", "Settlement", dest, flags=("--guarded", "--direct-entry"),
        reject="--guarded cannot be combined")
    hence("build", "Settlement", dest, peers=PEERS, flags=("--guarded",),
        reject="not allowed with argument")
    hence("build", "Settlement", dest, peers=PEERS, flags=("--gas",),
        reject="--closed-peers cannot be combined with --gas")
    assert not dest.exists()


def mutations(directory):
    # Reuse the actual compiler witness. Check the failing predicate in Lean,
    # independently of the package replay's byte-for-byte comparison.
    src = (directory / "Certificate.lean").read_text()
    defs = "\n".join(s for s in src.splitlines() if s.startswith(
        ("def code :", "def router :", "def callTraces :")))
    runtime = bytes.fromhex((directory / "runtime.hex").read_text())
    store = runtime.index(bytes.fromhex("600155")) + 1
    check = f"""import Hence.IR.Auto.Remote.Publication
import Hence.World.WriteSet
namespace Hence.PublicationTest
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
end Hence.PublicationTest
"""
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], check=True, input=check, text=True, cwd=ROOT)


def selective_mutations(directory):
    # Ask Lean about altered bytecode and a forged write footprint directly.
    expected = (directory / "Expected.lean").read_text()
    witness = (directory / "Certificate.lean").read_text()
    prefix = witness.split("theorem destinations", 1)[0].removeprefix("import Expected")
    runtime = bytes.fromhex((directory / "runtime.hex").read_text())
    locked = runtime.index(bytes.fromhex("5f5c")) + 1
    check = expected + "\n" + prefix + f"""
def validViews (c : Bytes) (w : List Nat) :=
  Remote.Window.checkReads c router (jumpdests c) w fields (pick tags readIds) paths
example : validViews code [1] = true := by native_decide
example : validViews code [] = false := by native_decide
example : validViews code [0,1] = false := by native_decide
example : validViews (code.set {locked} 0x50) [1] = false := by native_decide
end Hence.FixedRequest
"""
    subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], check=True, input=check, text=True, cwd=ROOT)


def run(root, anvil):
    if not __debug__:
        raise SystemExit("Publication checks require Python assertions")
    if anvil:
        from test_publication_anvil import pin_tools
        pin_tools()
    policy_flags(root)
    open_views = {"OracleCache": ["asset"], "SelectivePay": ["asset"], "SelfCache": ["source"]}
    for name in ("Settlement", "PublishPair", "PublishBatch", "BatchPay", "SelfPublish", *open_views):
        directory = root / name
        peers = PEERS if name == "PublishBatch" else None
        hence("build", name, directory, peers=peers)
        engine = {"Settlement": "fixed", "PublishPair": "cei"}.get(name)
        hence("verify", name, directory, peers=peers, engine=engine)
        report = json.loads((directory / "assumptions.json").read_text())
        assert "Delivery ∧ PrefixDelivery" in (directory / "Request.lean").read_text()
        assert report["stableLocalReads"] == {**open_views, "PublishBatch": ["serviceAddress"]}.get(name, [])
        assert report["guardedEntry"] == (name == "BatchPay" or name in open_views)
        if name in open_views:
            assert report["profile"] == "selective"
            assert report["openWhileLocked"] == open_views[name]
            assert report["totality"] == "Remote.Window.CheckedCalls"
            assert "Remote.Window.CheckedCalls" in (directory / "Expected.lean").read_text()
        elif name == "BatchPay":
            assert report["totality"] == "Timed.TotalWithPeers"
        else:
            assert report["profile"] == "publication"
            assert report["peer"] == ("closed" if peers else "abi-only")
    hence("verify", "PublishBatch", root / "PublishBatch", reject="approved --closed-peers")
    token = root / "Token"
    hence("build", "Token", token)
    hence("verify", "Token", token, engine="auto")
    assert "Delivery ∧ LocalDelivery" in (token / "Request.lean").read_text()
    report = json.loads((token / "assumptions.json").read_text())
    assert not report["guardedEntry"] and report["noReentry"]
    assert report["transient"] == "zero-writes-only"
    hence("verify", "Token", token, flags=("--guarded",), reject="--guarded rejects direct entry")
    subprocess.run(["lake", "env", "lean", "--trust=0", "tests/Reentry.lean"], cwd=ROOT, check=True)
    mutations(root / "Settlement")
    selective_mutations(root / "OracleCache")
    unsafe = json.loads(PEERS.read_text())
    unsafe["code"]["1024"] = "5f5f5f5f5f335af100"  # CALLER as the next destination
    bad = root / "dynamic.json"
    bad.write_text(json.dumps(unsafe))
    hence("build", "PublishBatch", root / "unsafe", peers=bad, reject="Direct.graph code peers = true")
    guard = root / "guard"
    hence("build", "Settlement", guard, engine="fixed", flags=("--guarded",))
    hence("verify", "Settlement", guard)
    assert "guardedEntry" not in json.loads((guard / "assumptions.json").read_text())
    if anvil:
        hence("build", "PublishPair", root / "guard-pair", engine="fixed", flags=("--guarded",))
        hence("build", "OracleCache", root / "guard-cache", engine="fixed", flags=("--guarded",))
        subprocess.run([sys.executable, "scripts/test_publication_anvil.py",
                        root / "PublishPair", root / "Settlement", root / "guard", root / "PublishBatch",
                        token, root / "guard-pair", root / "OracleCache", root / "SelectivePay",
                        root / "guard-cache", root / "SelfCache", root / "SelfPublish"],
                       cwd=ROOT, check=True)
    path = root / "OracleCache" / "Expected.lean"
    path.write_text(path.read_text().replace('["asset"]', '["stored"]'))
    hence("verify", "OracleCache", path.parent, reject="Expected.lean differs")
    path = root / "Settlement" / "Expected.lean"
    path.write_text(path.read_text().replace("World.Execution.WriteSet.Confined pinnedRuntime [1]", "True"))
    hence("verify", "Settlement", path.parent, reject="Expected.lean differs")
    print("Publication, common views, closed peers, guarded fallback and negative cases checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder), parser.parse_args().anvil)
