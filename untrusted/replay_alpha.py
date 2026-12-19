"""Rebuild both examples, check the shipped bytes and reject a changed runtime."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def hence(*args, reject=False):
    cmd = [sys.executable, "-B", "scripts/hence.py", *args]
    if not reject:
        subprocess.run(cmd, cwd=ROOT, check=True)
        return
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not result.returncode or "proof differs from required statement" not in result.stdout:
        raise SystemExit("unexpected mutation result\n" + result.stdout)
    print("Rejected changed Claim runtime with updated manifest")


def replay(tmp):
    for name, source, engine in (("Claim", "examples/auto/Claim.hence", "auto"),
                                  ("Count", "examples/fixed/Count.lean", "fixed")):
        package = ROOT / "artifacts" / name
        hence("verify", source, package, "--engine", engine)
        hence("build", source, tmp / name, "--engine", engine)
        for filename in ("abi.json", "creation.hex", "runtime.hex"):
            if (tmp / name / filename).read_bytes() != (package / filename).read_bytes():
                raise ValueError(f"{name} differs in {filename}")
    proof = tmp / "CountProof.lean"
    hence("prove", "examples/fixed/Count.lean", "--engine", "fixed", "--post", "increase",
        "result.total == total + args.n", "--package", "artifacts/Count", "--out", proof)
    if proof.read_bytes() != (ROOT / "artifacts/CountProof.lean").read_bytes():
        raise ValueError("Count proof changed")
    changed = tmp / "changed"
    shutil.copytree(ROOT / "artifacts/Claim", changed)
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
    subprocess.run([sys.executable, "-B", "scripts/test_uint_imports.py"], cwd=ROOT, check=True)


if __name__ == "__main__":
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        replay(Path(tmp))
    print("Alpha replay passed")
