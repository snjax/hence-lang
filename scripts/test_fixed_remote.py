"""Compile mixed Fixed code, then change the producer's untrusted answers."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_property
import fixed_views as compiler
from fixed_fixture import fixed_builds

ROOT = compiler.fixed.ROOT
BASE = ROOT / "examples/fixed"


def reject_candidate(source, folder, index=1, **change):
    # Regenerate the bytes AND the certificate with a wrong optimization.
    compile_runtime = compiler.fixed_update_image.compile_runtime

    def wrong(*args, **kwargs):
        plans = list(kwargs["remotes"])
        plans[index] = plans[index] | change
        kwargs["remotes"] = plans
        return compile_runtime(*args, **kwargs)

    with patch.object(compiler.fixed_update_image, "compile_runtime", wrong):
        try:
            compiler.run("build", source, folder, "native")
        except SystemExit as exc:
            if "Certificate.lean" not in str(exc):
                raise
            assert not folder.exists()
            print("Lean rejected generated code with changed", list(change))
            return
    raise AssertionError(f"accepted a different request or destination: {change}")


def address_inputs(folder):
    source = BASE / "AllowanceQuery.lean"
    files = compiler.run("build", source, folder / source.stem, "native")
    live, sync = json.loads(files["assumptions.json"])["staticcalls"]
    assert live["inputs"] == 2 and live["args"] == ["arg0", "arg1"]
    assert sync["inputs"] == 1 and sync["args"] == ["arg0", "self"]
    reject_candidate(source, folder / "reversed", index=0, args=["arg1", "arg0"])
    checks = compiler.fixed_updates.address_checks

    def too_short(types, reject):
        return checks(types[:1], reject)

    with patch.object(compiler.fixed_updates, "address_checks", too_short):
        reject_candidate(source, folder / "partial", index=0, args=live["args"])

def check_inline_width(source, folder):
    # A non-empty request allocates two words. Writing MSIZE in place of
    # 32 in the result guard would then accept the wrong ABI length.
    path = folder / source.name
    text = source.read_text().replace("_msg", "msg").replace('"count" []', '"balanceOf" [msg.self]')
    path.write_text(text)
    valid = compiler.run("build", path, folder / "singleArg", "native")
    assert "5afa3d60201416" in valid["runtime.hex"]
    remote = compiler.fixed_update_image.fixed_remote
    emit = remote.emit

    def too_wide(reads, arm, send, **options):
        def bad_length(fragment):
            send(fragment.replace("RETURNDATASIZE 32 EQ", "RETURNDATASIZE MSIZE EQ"))
        emit(reads, arm, bad_length, **options)

    bad = folder / "badLength"
    with patch.object(remote, "emit", too_wide):
        try:
            compiler.run("build", path, bad, "native")
        except SystemExit as exc:
            if "Certificate.lean" not in str(exc):
                raise
            assert not bad.exists()
            print("Lean rejected MSIZE as a one-word length after encoding an argument")
            return
    raise AssertionError("accepted a two-word length guard")


def main():
    modules = (*fixed_property.MODEL, fixed_property.LINK, "DSL.Fixed.Peer", "IR.Auto.Batch.PeerProperty")
    with fixed_builds(*modules) as plans, TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src, package = BASE / "OracleCache.lean", folder / "OracleCache"
        files = compiler.run("build", src, package)
        note = json.loads(files["assumptions.json"])
        assert note["profile"] == "abi-only" and note["requires"] == "Coverage.SupportedSeries"
        live, sync = note["staticcalls"]
        assert live["method"] == "balanceOf" and live["tag"] == 0x70a08231
        assert live["args"] == ["self"] and live["output"] is None
        assert sync == live | {"name": "sync", "output": 1}
        assert "Timed.TotalWithPeers " in files["Expected.lean"]
        if os.environ.get("FIXED_ANVIL") == "1":
            subprocess.run([sys.executable, "-B", "scripts/test_oracle_cache.py", package],
                           check=True, cwd=ROOT)
        proof = folder / "Constant.lean"
        fixed_property.prove(src, "token", proof, package, order="constant")
        assert "Timed.ExactPeerProperty " in proof.read_text()
        (package / "assumptions.json").write_text("{}")
        try:
            compiler.run("verify", src, package)
        except ValueError as exc:
            assert "assumptions.json differs" in str(exc)
        else:
            raise AssertionError("silent removal of support assumptions")
        reject_candidate(src, folder / "badTag", tag=live["tag"] ^ 1)
        reject_candidate(src, folder / "badWrite", output=0)
        address_inputs(folder)
        second = BASE / "CountCache.lean"
        files = compiler.run("build", second, folder / second.stem, "native")
        plan, = json.loads(files["assumptions.json"])["staticcalls"]
        assert plan == dict(name="refresh", method="count", args=[], tag=0x06661abd,
                            target=1, output=0)
        assert "5afa3d591416" in files["runtime.hex"]
        check_inline_width(second, folder)
        # The two CountCache definitions share a name but require separate plans.
        assert plans().misses == 4 and plans().hits >= 5, plans()


if __name__ == "__main__":
    main()
