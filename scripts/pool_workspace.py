"""Isolated workspace for compiling parameters into a local ThreePool template."""
from contextlib import nullcontext
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path("FormalEVM/DSL/ThreePool")


def stage(root):
    """Use only local sources. Never hard-link mutable files or inherit .work."""
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "FormalEVM.lean"):
        shutil.copy2(ROOT / name, root / name)
    for name in ("experiment/dispatch/erc20.selectors.json", "experiment/curve/abi.json"):
        (root / name).parent.mkdir(parents=True)
        shutil.copy2(ROOT / name, root / name)
    ignore = shutil.ignore_patterns(".git", ".work", ".lake", "__pycache__")
    for name in ("FormalEVM", "backend", "scripts", "examples"):
        shutil.copytree(ROOT / name, root / name, ignore=ignore)
    # Reuse Lake's dependency hashes, but leave the checkout and its lock untouched.
    cache = ROOT / ".lake"
    lock = cache / "fem-build.lock"
    if (cache / "build").is_dir():
        with lock.open("rb") if lock.is_file() else nullcontext() as stream:
            if stream:
                fcntl.flock(stream, fcntl.LOCK_SH)
            (root / ".lake").mkdir()
            subprocess.run(["cp", "-a", "--reflink=auto", cache / "build", root / ".lake"], check=True)
    assert not (root / ".work").exists() and not (root / ".git").exists()


def specialize(engine, source, folder, create):
    """Only the parsed Nat operands enter the private Lean source.

    Regenerate local proof hints from the independent model even on verify.
    No shipped script or module may be used as a Lean import.
    """
    import verify_three_pool as pool
    raw = pool.bounded(source / pool.RATE, 4096)
    if not create and pool.bounded(folder / pool.RATE, 4096) != raw:
        raise ValueError("Packaged DSL differs from the selected source")
    n, d = pool.parse_rate(raw)
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="specialized-", dir=work) as tmp:
        root = Path(tmp)
        stage(root)
        model = root / SOURCE
        path = model / "Liquidity.lean"
        template = path.read_text()
        base = "def lpRate (fee : Nat) := mulDiv fee 3 8"
        if template.splitlines().count(base) != 1 or template.count(base) != 1:
            raise ValueError("Expected the stock lpRate template")
        (model / pool.RATE).write_bytes(raw)
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

        def run(*args):
            result = subprocess.run([sys.executable, "-Bu", *args], env=env, cwd=root,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise ValueError(result.stdout[-4000:])
            return result.stdout

        if (n, d) != (3, 8):
            path.write_text(template.replace(base, f"def lpRate (fee : Nat) := mulDiv fee {n} {d}"))
            run("backend/three_pool.py", "--write")
        flags = ["--trust", "native"] if engine == "three-pool-linked" else []
        output = run("scripts/fem.py", "build" if create else "verify", SOURCE,
                     folder.absolute(), "--engine", engine, *flags)
        report = json.loads(output.splitlines()[-1])
        report["lpRate"] = {"numerator": n, "denominator": d}
        return report
