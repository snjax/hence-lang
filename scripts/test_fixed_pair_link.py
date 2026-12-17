"""Replay SharePool against two Token packages with different runtime images."""
import argparse
from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fem
import fixed_pair_scope
import fixed_views as views
import lake_build

BASE = views.fixed.ROOT / "examples/fixed"


def image(package, name):
    return bytes.fromhex((package / f"{name}.hex").read_text())


def missing_method(source):
    # Isolate both generated ABI checks from the verified joint proof. Changing
    # the DSL in a full replay would first invalidate the provider's own package.
    definitions = source.split("def Delivery : Prop :=", 1)[0]
    linker = source.split("namespace FormalEVM.PairLink\n", 1)[1]
    probe = definitions + "end FormalEVM.Request\nnamespace FormalEVM.PairLink\n"
    probe += linker.split("theorem fixed :", 1)[0]
    for k in range(2):
        start = linker.index(f"theorem matches{k} :")
        probe += linker[start:linker.index(f"theorem service{k} :", start)]
    probe += "end FormalEVM.PairLink\n"

    before, provider = probe.split("namespace Provider2DSL\n", 1)
    method = "  view balanceOf(owner : address) : uint256 => s.balances owner\n"
    assert provider.count(method) == 1
    changed = before + "namespace Provider2DSL\n" + provider.replace(method, "")
    args = ("env", "lean", "--trust=0", "--stdin")
    views.fixed._lake(*args, source=probe)
    result = lake_build.run(views.fixed.ROOT, *args, input=changed, text=True, capture_output=True)
    log = result.stdout + result.stderr
    assert result.returncode and log.count("error:") == 1, log
    assert "provider ABI mismatch at coinY" in log and "provider ABI mismatch at coinX" not in log, log
    print("Removing balanceOf from the second provider failed only its coinY ABI check.")


def controls(proof, packages, log):
    source = proof.read_text()
    definitions, rest = source.split("def Delivery : Prop :=", 1)
    statement = rest.split("#eval", 1)[0]
    assert "def images := [image1, image2]" in definitions
    assert "List Nat := [s.coinX, s.coinY]" in definitions
    client = "_root_.ClientDSL.SharePool"
    for name, label, subject in (("SharePool", "clientInputs", "client"), ("Token", "peerInputs", "provider")):
        rows = fixed_pair_scope.read(BASE / f"{name}.scope.json")
        assert f"Verified {subject} key separation from {len(rows)} requests" in log
        requests = ",\n  ".join(f"⟨{sender}, {value}, {list(data)}⟩" for sender, value, data in rows)
        assert f"def {label} : List PairScope.Request := [\n  {requests}]" in definitions
    for goal in (f"FixedPeers targets {client}.methods", f"Routes roles targets {client}.methods",
                 f"Batch.PairScope.Covered {client}.methods rd0 wr0 clientInputs",
                 f"Timed.DeployedApart init0 image0 p0 {client}.init {client}.State.coinX {client}.State.coinY",
                 "Remote.Supplies roles images", "Remote.Services", "Batch.PairHistory.WithRoles",
                 "Batch.PairHistory.WithServices"):
        assert goal in statement, goal
    effects = []
    for i, package in enumerate(packages):
        boot = image(package, "creation")
        assert f"def init{i} : Bytes := {list(boot)}" in definitions
        assert f"def image{i} : Bytes := {list(image(package, 'runtime'))}" in definitions
        assert f"Batch.PairCertificate init{i} image{i} p{i}" in statement
        assert f"Batch.PairNetwork.Deployments init{i} image{i} p{i}" in statement
        assert f"p{i}.allowSuffix = {str(views._suffix_hint(boot)).lower()}" in statement
        if i:
            methods = f"_root_.Provider{i}DSL.Token.methods"
            effect = (f"PairHistory.Responds image{i} Provider{i}.slots Provider{i}.pairBase "
                      f"Provider{i}.condition r{i} Provider{i}.events {methods} gs{i} rd{i} wr{i}")
            for goal in (f"Batch.PairHistory.Total init{i} image{i} p{i}",
                         f"Batch.PairScope.VisitScope {methods} rd{i} wr{i} peerInputs",
                         f"IR.Auto.Coverage.NoPeers {methods} gs{i}",
                         f"role{i-1}.all (fun h => decide (h ∈ {methods}.map Endpoint.header)) = true",
                         f"Remote.Service ({effect}) role{i-1} image{i}"):
                assert goal in statement, goal
            effects.append(effect)
    # Both providers must track their own state across the *same* sequence
    # of calls, including visits to the other token and parent rollbacks.
    combined = "(fun a b j f o => " + " ∨ ".join(f"{effect} a b j f o" for effect in effects) + ")"
    assert f"Remote.Services {combined} roles images" in statement
    assert f"targets images {combined}" in statement.split("Batch.PairHistory.WithServices", 1)[1]
    for i, effect in enumerate(effects, 1):
        tracked = effect.replace("PairHistory.Responds", "PairHistory.Tracks", 1)
        assert f"{tracked} {combined}" in statement, tracked
        inputs = statement.split(f"Batch.PairHistory.Total init{i}", 1)[1].split(" ∧", 1)[0]
        assert f"Batch.PairHistory.FromHistory init{i}{inputs} {combined}" in statement, inputs
    receipt = json.loads(proof.with_name(proof.name + ".trust.json").read_text())
    assert receipt["sourceProofSHA256"] == hashlib.sha256(proof.read_bytes()).hexdigest()
    assert receipt["theorem"] == "FormalEVM.Request.delivered" and receipt["policy"] == "native"
    assert {a["provider"] for a in receipt["additional"]} == {"native_decide"}
    for module in ("Client", "Provider1", "Provider2", "PairLink"):
        assert any(a["name"].startswith(f"FormalEVM.{module}.") for a in receipt["additional"]), module
    missing_method(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("pool", "coinX", "coinY"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    assert image(args.coinX, "runtime") != image(args.coinY, "runtime"), "provide different Token images"
    assert json.loads((args.coinX / "abi.json").read_text()) == json.loads((args.coinY / "abi.json").read_text())
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "Linked.lean"
        command = ["fem.py", "link-roles", BASE / "SharePool.lean", args.pool,
                   "--peer", "coinX", BASE / "Token.lean", args.coinX,
                   "--peer", "coinY", BASE / "Token.lean", args.coinY,
                   "--pair-scope", BASE / "SharePool.scope.json", "--peer-scope", BASE / "Token.scope.json",
                   "--distinct", "coinX", "coinY", "--trust", "native", "--out", out]
        with patch.object(sys, "argv", list(map(str, command))), redirect_stdout(StringIO()) as output:
            fem.main()
        print(output.getvalue(), end="", flush=True)
        controls(out, (args.pool, args.coinX, args.coinY), output.getvalue())


if __name__ == "__main__":
    main()
