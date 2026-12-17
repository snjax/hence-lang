"""Isolated workspace for compiling parameters into a local ThreePool template."""
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path("FormalEVM/DSL/ThreePool")


def _sources(root, package=None):
    """Use only local sources. Never hard-link mutable files or inherit .work."""
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "FormalEVM.lean"):
        shutil.copy2(ROOT / name, root / name)
    for name in ("experiment/dispatch/erc20.selectors.json", "experiment/curve/abi.json"):
        (root / name).parent.mkdir(parents=True)
        shutil.copy2(ROOT / name, root / name)
    ignored = shutil.ignore_patterns(".git", ".work", ".lake", "__pycache__")

    def ignore(folder, names):
        skip = ignored(folder, names)
        # A client may keep its delivery under examples/. Do not even stage it.
        if package is not None and Path(folder) == package.parent:
            skip.add(package.name)
        return skip

    for name in ("FormalEVM", "backend", "scripts", "examples"):
        shutil.copytree(ROOT / name, root / name, ignore=ignore)
    assert not (root / ".work").exists() and not (root / ".git").exists()


def _copy(build, root):
    lake = root / ".lake"
    lake.mkdir(exist_ok=True)
    if (lake / "build").exists() or (lake / "build").is_symlink():
        raise FileExistsError(lake / "build")
    subprocess.run(["cp", "-a", "--reflink=auto", build, lake / "build"], check=True)


def _digest(root):
    """Content-address regular files only, including relative paths and binary inputs."""
    h = hashlib.sha256()
    if root.is_symlink() or not root.is_dir():
        raise ValueError("Expected a local directory")
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise ValueError("Unexpected link in local snapshot")
        if path.is_dir():
            continue
        if not path.is_file():
            raise ValueError("Expected regular files in local snapshot")
        h.update(os.fsencode(path.relative_to(root)) + b"\0")
        h.update(hashlib.sha256(path.read_bytes()).digest())
    return h.hexdigest()


@contextmanager
def _locked(mode):
    lake = ROOT / ".lake"
    lake.mkdir(exist_ok=True)
    with (lake / "fem-build.lock").open("a") as lock:
        fcntl.flock(lock, mode)
        yield lake / "three-pool-local-v1"


def _seed(root, key=None):
    """Take a private copy under the same lock as local Lake writers."""
    expected = None
    with _locked(fcntl.LOCK_SH) as slot:
        if key and slot.is_dir() and not slot.is_symlink():
            stamp = slot / "stamp"
            if stamp.is_file() and not stamp.is_symlink() and stamp.stat().st_size <= 256:
                saved = stamp.read_bytes().split()
                build = slot / "build"
                if (len(saved) == 2 and saved[0] == key and build.is_dir()
                        and not build.is_symlink()):
                    _copy(build, root)
                    expected = saved[1]
        if expected is None:
            build = ROOT / ".lake/build"
            if build.is_dir():
                _copy(build, root)
            return False
    # Do the integrity pass after releasing the lock, on our private copy.
    try:
        if _digest(root / ".lake/build").encode() == expected:
            return True
    except (ValueError, OSError):
        pass
    shutil.rmtree(root / ".lake/build")
    return _seed(root)


def _publish(root, key):
    """Publish only Lake artifacts, never the workspace, package or replay report."""
    build = root / ".lake/build"
    try:
        digest = _digest(build)
        with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
            entry = Path(tmp)
            build.rename(entry / "build")
            (entry / "stamp").write_bytes(key + b" " + digest.encode())
            with _locked(fcntl.LOCK_EX) as slot:
                if slot.exists():
                    if slot.is_symlink() or not (slot / "stamp").is_file():
                        return
                    shutil.rmtree(slot)
                entry.rename(slot)
    except (ValueError, OSError):
        # Reuse is optional, e.g. .work may be on another filesystem.
        pass


def stage(root):
    """Test workspaces always start from the local checkout's normal build."""
    _sources(root)
    _seed(root)


def specialize(engine, source, folder, create, *, gas=False, trace=None, requests=None):
    """The selected bytes are read by the same Lean code as the stock rule.

    Regenerate local proof hints from the independent model even on verify.
    No shipped script or module may be used as a Lean import.
    """
    import verify_three_pool as pool
    raw = pool.bounded(source / pool.RATE, 4096)
    if not create and pool.bounded(folder / pool.RATE, 4096) != raw:
        raise ValueError("Packaged DSL differs from the selected source")
    pool.parse_rate(raw)
    package = folder.resolve()
    lake = (ROOT / ".lake").resolve()
    if package.is_relative_to(lake) or lake.is_relative_to(package):
        raise ValueError("Keep the package separate from the local Lake cache")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="specialized-", dir=work) as tmp:
        root = Path(tmp)
        _sources(root, package)
        path = root / SOURCE / pool.RATE
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

        def run(*args):
            result = subprocess.run([sys.executable, "-Bu", *args], env=env, cwd=root,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise ValueError(result.stdout[-4000:])
            return result.stdout

        template = hashlib.sha256(path.read_bytes()).hexdigest()
        path.write_bytes(raw)
        if (source / "Contract.lean").is_file():
            for name in pool.RECURRENCES:
                (path.parent / name).write_bytes(pool.bounded(source / name, 4096))
        # Key the actual frozen tree, including .fem inputs, compiler, Lean sources,
        # toolchain and build configuration. Lake still checks every import and
        # dependency trace, even on a hit. No lock spans a compiler or verifier.
        key = f"{engine}:{template}:{_digest(root)}".encode()
        hit = _seed(root, key)
        run("backend/three_pool.py", "--write")
        flags = ["--trust", "native"] if engine == "three-pool-linked" else []
        if gas:
            # Evaluate gas certificates in the regenerated workspace too.
            flags.append("--gas")
        if trace is not None:
            flags.extend(["--replay", trace.absolute()])
        if requests is not None:
            flags.extend(["--requests", requests.absolute()])
        output = run("scripts/fem.py", "build" if create else "verify", SOURCE,
                     folder.absolute(), "--engine", engine, *flags)
        report = json.loads(output.splitlines()[-1])
        if not hit:
            _publish(root, key)
        return report
