"""Direct-entry tokens need proof of a free gate throughout a linked client history."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_views as v
import fixed_pair_certificate as pairs

ROOT = v.fixed.ROOT
TOKEN = ROOT / "examples/fixed/Token.lean"
POOL = ROOT / "examples/fixed/SharePool.lean"
DENIED = "Token: --direct-entry requires a local --peer provider in a mixed-table link"


def reject(*args, expected=DENIED):
    proc = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", *args, "--trust", "native"],
                          cwd=ROOT, capture_output=True, text=True)
    if proc.returncode != 1 or expected not in proc.stderr:
        raise AssertionError((args, proc.returncode, proc.stdout, proc.stderr))
    print(*args[:1], expected, flush=True)


def check(pool, guarded, direct):
    assert pairs.direct(v._image(direct, "runtime"))
    assert not pairs.direct(v._image(guarded, "runtime"))
    # Same ABI, source, and policy. Distinguish the two verified byte images.
    assert (guarded / "assumptions.json").read_bytes() == (direct / "assumptions.json").read_bytes()
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "Linked.lean"
        subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "link-roles", POOL, pool,
                        "--peer", "coinX", TOKEN, guarded, "--peer", "coinY", TOKEN, direct,
                        "--pair-scope", POOL.with_suffix(".scope.json"),
                        "--peer-scope", TOKEN.with_suffix(".scope.json"),
                        "--flow-rules", POOL.with_suffix(".rules"),
                        "--trust", "native", "--out", out], cwd=ROOT, check=True)
        proof = out.read_text()
        statement = proof.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
        for clause in ("Batch.PairHistory.WithServices init0", "Batch.PairHistory.FromHistory init1",
                       "Batch.PairHistory.FromActivation init2", "PairHistory.Responds image1",
                       "PairHistory.RespondsAt false image2", "gs2 rd2 wr2 false",
                       "Batch.PairScope.VisitScope _root_.Provider2DSL.Token.methods",
                       "Batch.Asset.Settles Provider2.accountBase _root_.Provider2DSL.Token.methods"):
            assert clause in statement, clause
        assert "Batch.PairHistory.FromHistory init2" not in statement
        assert statement.count("Batch.Asset.History ") == 5
        assert statement.count("Batch.Asset.MixedHistory ") == 5
        assert "mixed1 mixed2" in proof and "mixed2 mixed1" in proof
        assert statement.count("(provider1 rd1 wr1) (provider2 rd2 wr2)") == 4
        assert statement.count("(provider2 rd2 wr2) (provider1 rd1 wr1)") == 1
        assert "audit1 audit2" in proof and "audit2 audit1" in proof
        for i in (1, 2):
            assert f"Asset.scopedProvider init{i} image{i} " in proof
            assert f"Asset.scopedAudit (book := Provider{i}.accountBase)" in proof
            assert f"Batch.Asset.Complete (provider{i} rd{i} wr{i})" in statement
        assert "Provider2.certified.localTotal" in proof and "PairHistory.fromActivation" in proof
        audit = json.loads(out.with_name(out.name + ".trust.json").read_text())
        assert audit["theorem"] == "Hence.Request.delivered" and audit["policy"] == "native"
        assert {a["provider"] for a in audit["additional"]} == {"native_decide"}
    reject("link-roles", TOKEN, direct, "--peer", "coinX", TOKEN, guarded)
    reject("link-roles", TOKEN, direct, "--token", "coinX")
    for first, second in ((direct, guarded), (guarded, direct)):
        reject("upgrade", TOKEN, first, TOKEN, second, "--engine", "fixed")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "out"
        reject("certify", TOKEN, out, "--engine", "fixed", "--direct-entry", "--token", "coinX",
               "--pair-scope", ROOT / "examples/fixed/Token.scope.json",
               expected="--direct-entry requires --pair-scope without --token")
        assert not out.exists()
        # A valid direct runtime spliced into the wrong package must fail the
        # independent byte comparison before reaching the entry policy.
        crossed = Path(tmp) / "crossed"
        shutil.copytree(guarded, crossed)
        shutil.copyfile(direct / "runtime.hex", crossed / "runtime.hex")
        reject("upgrade", TOKEN, guarded, TOKEN, crossed, "--engine", "fixed",
               expected="creation.hex differs from local compilation")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for package in ("pool", "guarded", "direct"):
        p.add_argument(package, type=Path)
    args = p.parse_args()
    check(args.pool.resolve(), args.guarded.resolve(), args.direct.resolve())
