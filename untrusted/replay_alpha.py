"""Replay an unpacked release or test current tools against the frozen alpha.2 examples."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = (("Claim", "examples/auto/Claim.hence", "auto"),
            ("Count", "examples/fixed/Count.lean", "fixed"))


def hashes(folder):
    return {p.relative_to(folder).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in folder.rglob("*") if p.is_file()}


def frozen_artifacts():
    base = ROOT / "tests/alpha.2"
    artifacts = base / "artifacts"
    files = {"artifacts/" + path: sha for path, sha in hashes(artifacts).items()}
    for _, source, _ in EXAMPLES:
        files[source] = hashlib.sha256((ROOT / source).read_bytes()).hexdigest()
    if files != json.loads((base / "sha256.json").read_bytes()):
        raise ValueError("alpha.2 inputs or packaged files differ from the release")
    return artifacts


def hence(*args, reject=False):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", *args]
    if not reject:
        subprocess.run(cmd, cwd=ROOT, check=True)
        return
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 1 or not result.stdout.rstrip().endswith("hence: proof differs from required statement"):
        raise SystemExit("expected a proof mismatch\n" + result.stdout)


def replay(tmp, compat=False):
    artifacts = frozen_artifacts() if compat else ROOT / "artifacts"
    for name, source, engine in EXAMPLES:
        package, rebuilt = artifacts / name, tmp / name
        migrate = compat and name == "Claim"
        hence("verify", source, package, "--engine", engine, reject=migrate)
        hence("build", source, rebuilt, "--engine", engine)
        before, after = hashes(package), hashes(rebuilt)
        if compat:
            expected = {"AutoProof.lean", "manifest.json"} if migrate else set()
            changed = {f for f in before if before[f] != after.get(f)}
            if before.keys() != after.keys() or changed != expected:
                raise ValueError(f"{name} unexpected package changes: {sorted(changed | (after.keys() - before.keys()))}")
        else:
            for filename in ("abi.json", "creation.hex", "runtime.hex"):
                if before[filename] != after[filename]:
                    raise ValueError(f"{name} differs in {filename}")
        if migrate:
            hence("verify", source, rebuilt, "--engine", engine)
            print("Claim required a new certificate. Verified the original bytecode with the new proof.")
    proof = tmp / "CountProof.lean"
    hence("prove", "examples/fixed/Count.lean", "--engine", "fixed", "--post", "increase",
        "result.total == total + args.n", "--package", artifacts / "Count", "--out", proof)
    if proof.read_bytes() != (artifacts / "CountProof.lean").read_bytes():
        raise ValueError("Count proof changed")
    # Mutate the package that passed verification, never a stale certificate.
    changed = tmp / "changed"
    shutil.copytree((tmp if compat else artifacts) / "Claim", changed)
    code = changed / "runtime.hex"
    original = code.read_text()
    if not original.startswith("0x5f"):
        raise ValueError("unexpected Claim prefix")
    code.write_text("0x00" + original[4:])
    manifest = changed / "manifest.json"
    obj = json.loads(manifest.read_bytes())
    obj[code.name] = hashlib.sha256(code.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
    hence("verify", "examples/auto/Claim.hence", changed, "--engine", "auto", reject=True)
    print("Rejected changed Claim runtime with updated manifest")
    subprocess.run([sys.executable, "-B", "scripts/test_uint_imports.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compat", action="store_true", help="use the alpha.2 fixtures in the repository")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        replay(Path(tmp), args.compat)
    print("Alpha.2 compatibility checks passed" if args.compat else "Alpha replay passed")
