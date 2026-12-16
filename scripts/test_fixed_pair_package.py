"""Exercise regeneration and manifest matching independently of the costly history replay."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_views as views
from test_fixed_pair_certificate import GRANTS, TICKETS


def reject(message, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError as error:
        if message not in str(error):
            raise
    else:
        raise AssertionError(f"expected rejection for {message}")


def exercise(folder, name, program, *, remote):
    path = folder / f"{name}.lean"
    path.write_text(program)
    out = folder / name
    reject("--gas", views.run, "build", path, out, "native", gas=True)
    assert not out.exists()
    out.mkdir()
    args = path, out, "native"

    def generate(action, **opts):
        return views.generate_package(action, *args, program, mixed_built=True, **opts)

    # Infer once from the trusted source. Every call still regenerates the
    # bytecode, manifest and all proof sources from that unmodified proposal.
    rows = views.propose(views.prelude(path), name)
    with patch.object(views, "propose", return_value=rows):
        files = generate("build", expected_calls=100, allow_constructor_suffix=remote)
        for key, contents in files.items():
            (out / key).write_text(contents)
        expected = files["Expected.lean"]
        assert "Batch.PairCertificate " in expected and "Batch.PairHistory.Total " in expected
        assert f"p.allowSuffix = {str(remote).lower()}" in expected
        assert "FixedRequest.certified.total" in files["Request.lean"]
        meta = json.loads(files["assumptions.json"])
        assert meta["totality"] == "PairHistory.Total"
        scope = ["LP.Separate", "PairHistory.Covers"]
        assert set(meta["pairScope"]) == set(scope)
        assert meta["requires"] == scope + (["Coverage.SupportedSeries"] if remote else [])
        if remote:
            assert meta["profile"] == "abi-only" and meta["acknowledgement"] == "true-only"
            assert meta["calls"][0]["signature"] == "transferFrom(address,address,uint256)"
        else:
            assert meta["profile"] == "local" and not meta["staticcalls"] and "calls" not in meta
        reject("--gas", views.run, "verify", *args, gas=True)
        for action in ("verify", "renew"):
            assert generate(action) == files
            manifest = out / "assumptions.json"
            manifest.unlink()
            reject("assumptions.json differs", generate, action)
            weakened = dict(meta, requires=meta["requires"][1:])
            manifest.write_text(json.dumps(weakened, sort_keys=True, indent=2) + "\n")
            reject("assumptions.json differs", generate, action)
            manifest.write_text(files["assumptions.json"])
            (out / "Expected.lean").write_text(expected.replace("PairHistory.Total", "PairCertificate"))
            reject("Expected.lean differs", generate, action)
            (out / "Expected.lean").write_text(expected)


if __name__ == "__main__":
    views.build_modules(*views.MIXED, *views.address_modules(TICKETS), "IR.Auto.Batch.PairHistory")
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), "Tickets", TICKETS, remote=True)
        exercise(Path(tmp), "Grants", GRANTS, remote=False)
    print("Regenerated both pair packages and rejected missing or weakened history requests.")
