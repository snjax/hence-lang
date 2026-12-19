"""Generative upgrade checks, including individually valid but incompatible releases."""
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
from auto_upgrade import Artifact, upgrade
from verify_auto import ROOT, WORK


def exercise(path, first=None):
    src = ROOT / "examples/auto/Reserve.hence"
    replacement = src.with_name("ReserveV2.hence")
    if first is None:
        first = auto.build(src, path / "initial")
        second = auto.build(replacement, path / "second", pinned=auto.previous(first))
        assert auto.previous(second) == {"held": 0, "peak": 1}
        proof = path / "accepted.lean"
        upgrade(src, first, replacement, second, proof)
        assert "theorem verified : Replacement" in proof.read_text()

    for label, fields, limit in (("moved", "peak, held", 20000),
                                 ("tight", "held", 9999)):
        raw = f"""contract Candidate {{
  state {fields}: Nat
  invariant held <= {limit}
  external view available() = {limit} - held
}}"""
        candidate = path / f"{label}.hence"
        candidate.write_text(raw)
        folder = auto.build(candidate, path / label)
        b = Artifact.read(candidate, folder)
        assert b.slots["held"] == int(label == "moved")
        out = path / f"{label}.lean"
        try:
            upgrade(src, first, candidate, folder, out)
        except SystemExit as exc:
            if "omega could not prove" not in str(exc):
                raise
            assert not out.exists()
            print(f"Rejected {label} despite two valid individual certificates", flush=True)
        else:
            raise AssertionError(f"accepted {label}")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp))
