"""Build the optional, pinned EVMLean bridge without touching the root lakefile."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXTERNAL = ROOT / ".work/evmlean"
REVISION = "771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0"
REPOSITORY = "https://github.com/lefterislazar/EVMLean.git"
LOCAL = ["FormalEVM/EVM/" + name for name in ("Bytes", "Machine", "Replay", "Path", "Wide")]
LOCAL.append("FormalEVM/Stable/Code")
BRIDGE = ["Word", "Frame", "Step", "Block", "Stable"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOTS = {"aligned", "Block.path", "Block.transfer", "stableProduct"}
ENV = dict(os.environ)
ENV.pop("LEAN_PATH", None)
ENV.setdefault("LEAN_NUM_THREADS", "2")


def run(*args, cwd=EXTERNAL, capture=False, env=ENV):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, check=True,
                            stdout=subprocess.PIPE if capture else None)
    if capture:
        return result.stdout.strip()


def checkout(path, url, revision):
    if not (path / ".git").exists():
        path.mkdir(parents=True, exist_ok=True)
        if any(path.iterdir()):
            raise SystemExit(f"expected empty checkout at {path}")
        run("git", "init", "-q", cwd=path)
        run("git", "remote", "add", "origin", url, cwd=path)
        run("git", "fetch", "--depth=1", "origin", revision, cwd=path)
        run("git", "checkout", "--detach", revision, cwd=path)
    actual = run("git", "rev-parse", "HEAD", cwd=path, capture=True)
    if actual != revision or run("git", "status", "--porcelain", cwd=path, capture=True):
        raise SystemExit(f"expected clean checkout of {revision} at {path}")


def prepare():
    checkout(EXTERNAL, REPOSITORY, REVISION)
    manifest = json.loads((EXTERNAL / "lake-manifest.json").read_text())
    mathlib = next(pkg for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    checkout(EXTERNAL / ".lake/packages/mathlib", mathlib["url"], mathlib["rev"])
    if not (EXTERNAL / ".lake/build/lib/lean/Ethereum/Theory/OpcodeLemmas.olean").exists():
        modules = {m for p in (EXTERNAL / "Ethereum").rglob("*.lean")
                   for m in re.findall(r"^import (Mathlib\.[\w.]+)", p.read_text(), re.M)}
        run("lake", "exe", "cache", "get", *sorted(modules))
    run("lake", "--log-level=error", "build", "Ethereum.Theory.OpcodeLemmas")
    paths = run("lake", "env", "printenv", "LEAN_PATH", capture=True)
    return [str((EXTERNAL / p).resolve()) for p in paths.split(os.pathsep)]


def check_report(text):
    print(text, flush=True)
    seen = set()
    for name, ax in re.findall(r"'FormalEVM\.Bridge\.([\w.]+)' depends on axioms: \[([^\]]*)\]", text):
        seen.add(name)
        extra = set(ax.split(", ")) - ALLOWED
        if extra:
            raise SystemExit(f"unexpected axioms for {name}: {extra}")
    if seen != ROOTS:
        raise SystemExit(f"unexpected roots {seen}")


def verify(path, paths):
    toolchain = (EXTERNAL / "lean-toolchain").read_text().strip()
    lean = ["lean", "+" + toolchain]
    env = {**ENV, "LEAN_PATH": os.pathsep.join([str(path), *paths])}
    for module in [*LOCAL, *BRIDGE, "Audit"]:
        print(f"Checking {module}", flush=True)
        source = Path(module + ".lean")
        origin = (ROOT if module in LOCAL else HERE) / source
        (path / source).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(origin, path / source)
        log = run(*lean, "-s", "65536", "-DElab.async=false", "-o", module + ".olean",
                  source, cwd=path, capture=(module == "Audit"), env=env)
        if module == "Audit":
            check_report(log)
    checker = Path(run(*lean, "--print-prefix", cwd=path, capture=True)) / "bin/leanchecker"
    # Keep imports in one process per module. Concurrent olean replays of
    # these large imports can crash the 4.36.0 checker on some systems.
    for module in BRIDGE:
        run(checker, "-v", module, cwd=path, env={**env, "LEAN_NUM_THREADS": "1"})


if __name__ == "__main__":
    run(sys.executable, "-B", HERE / "inventory.py", cwd=ROOT)
    deps = prepare()
    with tempfile.TemporaryDirectory(dir=ROOT / ".work", prefix="evmlean-check-") as tmp:
        verify(Path(tmp), deps)
