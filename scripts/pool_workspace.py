"""Isolated workspace for compiling parameters into local protocol templates."""
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path("Hence/DSL/ThreePool")
STABLE = b"stable-linked:"


def _sources(root, package=None, *, market=False):
    """Use only local sources. Never hard-link mutable files or inherit .work."""
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "Hence.lean"):
        shutil.copy2(ROOT / name, root / name)
    for name in ("experiment/dispatch/erc20.selectors.json", "experiment/curve/abi.json",
                 "experiment/uniswap/upstream/exchange.txt", "experiment/uniswap/original.hex"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, root / name)
    for name in ("trusted/DeliveryClosure.lean.in", "trusted/delivery-roots.txt",
                 "trusted/ProtocolClaims.lean.in", "trusted/ProtocolCheck.lean.in",
                 "trusted/FactoryClaim.lean.in", "trusted/factory-roots.txt"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, root / name)
    ignored = shutil.ignore_patterns(".git", ".work", ".lake", "__pycache__")

    def ignore(folder, names):
        skip = ignored(folder, names)
        # A client may keep its delivery under examples/. Do not even stage it.
        if package is not None and Path(folder) == package.parent:
            skip.add(package.name)
        return skip

    for name in ("Hence", "backend", "scripts"):
        shutil.copytree(ROOT / name, root / name, ignore=ignore)
    if market:
        # User edits and other deliveries under examples/ must neither reach
        # the compiler nor evict a checked fee. Freeze only Lake's declared
        # example inputs. The selected contract still goes through the CLI.
        config = tomllib.loads((root / "lakefile.toml").read_text())
        for entry in config.get("input_file", ()):
            rel = Path(entry["path"])
            if rel.is_absolute() or ".." in rel.parts:
                raise ValueError("Expected a local Lake input")
            if not rel.is_relative_to("examples"):
                continue
            if package and (ROOT / rel).resolve().is_relative_to(package):
                raise ValueError("Package overlaps a Lake input")
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / rel, root / rel)
    else:
        shutil.copytree(ROOT / "examples", root / "examples", ignore=ignore)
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
def _locked(mode, key=None):
    lake = ROOT / ".lake"
    lake.mkdir(exist_ok=True)
    with (lake / "hence-build.lock").open("a") as lock:
        fcntl.flock(lock, mode)
        if key and key.startswith(STABLE):
            yield lake / "stable-linked-local-v1"
        else:
            market = key and key.startswith((b"market-slices:", b"market:"))
            yield lake / ("market-slices-local-v1" if market else "three-pool-local-v1")


def _slots(slot):
    # Keep a bounded pair for alternating Market fees. Never merge artifacts
    # between variants. ThreePool retains its single slot.
    if slot.name == "market-slices-local-v1":
        return (slot, slot.with_name("market-slices-prior-v1"))
    return (slot,)


def _stamp(slot):
    stamp, build = slot / "stamp", slot / "build"
    if (slot.is_dir() and not slot.is_symlink() and stamp.is_file()
            and not stamp.is_symlink() and stamp.stat().st_size <= 256
            and build.is_dir() and not build.is_symlink()):
        saved = stamp.read_bytes().split()
        if len(saved) == 2:
            return saved
    return None


def _seed(root, key=None):
    """Take a private copy under the same lock as local Lake writers."""
    expected = None
    standalone = key and key.startswith(STABLE)
    with _locked(fcntl.LOCK_SH, key) as slot:
        if key:
            for candidate in _slots(slot):
                saved = _stamp(candidate)
                if saved and saved[0] == key:
                    _copy(candidate / "build", root)
                    expected = saved[1]
                    break
        if expected is None:
            # Linked Stable has a separate Lake project. The host's build
            # contains unrelated modules and must never be its fallback.
            if standalone:
                return False
            build = ROOT / ".lake/build"
            if build.is_dir():
                _copy(build, root)
            return False
    # Do the integrity pass after releasing the lock, on our private copy.
    try:
        if _digest(root / ".lake/build").encode() == expected:
            return expected
    except (ValueError, OSError):
        pass
    shutil.rmtree(root / ".lake/build")
    return False if standalone else _seed(root)


def _publish(root, key, previous=None):
    """Publish only Lake artifacts, never the workspace, package or replay report."""
    build = root / ".lake/build"
    try:
        digest = _digest(build)
        if digest.encode() == previous:
            return
        with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
            entry = Path(tmp)
            build.rename(entry / "build")
            (entry / "stamp").write_bytes(key + b" " + digest.encode())
            with _locked(fcntl.LOCK_EX, key) as slot:
                # Update a matching entry (e.g. after explain), use free
                # capacity first, then evict the oldest complete snapshot.
                options = []
                for path in _slots(slot):
                    saved = _stamp(path)
                    if saved:
                        options.append((0 if saved[0] == key else 2, path.stat().st_mtime_ns, path))
                    elif not (path.exists() or path.is_symlink()):
                        options.append((1, 0, path))
                if not options:
                    return
                chosen = min(options)[2]
                if chosen.exists():
                    shutil.rmtree(chosen)
                entry.rename(chosen)
    except (ValueError, OSError):
        # Reuse is optional, e.g. .work may be on another filesystem.
        pass


def stage(root):
    """Test workspaces always start from the local checkout's normal build."""
    _sources(root)
    _seed(root)


def separate_package(folder):
    package = folder.resolve()
    lake = (ROOT / ".lake").resolve()
    if package.is_relative_to(lake) or lake.is_relative_to(package):
        raise ValueError("Keep the package separate from the local Lake cache")


def _stable_key(root, modules):
    """Pin the host, generated library names and toolchain across DSL edits."""
    h = hashlib.sha256(subprocess.check_output(["lean", "--githash"], cwd=root))
    h.update(_digest(ROOT / "Hence").encode())
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    paths = [ROOT / name for name in ("Hence.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    paths.extend(ROOT / item["path"] for item in config.get("input_file", ()))
    paths.extend(root / name for name in ("lakefile.toml", "lean-toolchain"))
    for path in paths:
        h.update(hashlib.sha256(path.read_bytes()).digest())
    h.update(json.dumps(sorted(modules)).encode())
    return STABLE + h.hexdigest().encode()


def _stable_invalidate(build, sources):
    """Force recompilation of changed modules and their transitive importers."""
    old = json.loads((build / "hence-sources.json").read_bytes())
    if old == sources:
        return
    if not isinstance(old, dict) or old.keys() != sources.keys():
        raise ValueError("Different generated modules")
    changed = {name for name in sources if old[name] != sources[name]}
    for name in sources:
        rel = Path(*name.split("."))
        # Local Lake records every transitive import for this module. Never
        # open paths from its setup file. The old private project is gone.
        setup = json.loads((build / "ir" / rel.with_suffix(".setup.json")).read_bytes())
        if (not isinstance(setup, dict) or setup.get("name") != name
                or not isinstance(setup.get("importArts"), dict)):
            raise ValueError("Missing local import metadata")
        if name in changed or not changed.isdisjoint(setup["importArts"]):
            for suffix in (".trace", ".olean"):
                (build / "lib/lean" / rel.with_suffix(suffix)).unlink(missing_ok=True)


@contextmanager
def stable_build(root, package, modules):
    """Reuse only a previously audited local build in a fresh generated project."""
    if (root / ".lake").exists() or (root / ".lake").is_symlink():
        raise ValueError("Expected a fresh Stable workspace")
    if os.environ.get("HENCE_STABLE_CACHE") == "0" or package.resolve().is_relative_to(ROOT / "Hence"):
        yield
        return
    build = root / ".lake/build"
    try:
        key = _stable_key(root, modules)
        sources = {}
        for name in modules:
            path = root / Path(*name.split(".")).with_suffix(".lean")
            sources[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        previous = _seed(root, key)
        if previous:
            try:
                _stable_invalidate(build, sources)
            except (OSError, ValueError):
                shutil.rmtree(build)
                previous = False
    except (ValueError, OSError, subprocess.CalledProcessError):
        # An unavailable cache or a partial copy must leave a clean build.
        shutil.rmtree(root / ".lake", ignore_errors=True)
        if (root / ".lake").exists():
            raise
        yield
        return
    yield
    # The caller has completed source checking, replay and package comparison.
    # Retain one project, even when the caller alternates many DSL edits.
    try:
        (build / "hence-sources.json").write_text(json.dumps(sources, sort_keys=True))
        if sum(p.stat().st_size for p in build.rglob("*")) <= 256 * 1024**2:
            _publish(root, key, previous)
    except OSError:
        pass


def _failure(output):
    """Keep the first Lean source error when parallel Lake jobs outlive it."""
    if len(output) <= 4000:
        return output
    first = re.search(r"(?m)^(?:error: [^\n]*?\.lean:\d+:\d+:|[^\n]*?\.lean:\d+:\d+: error:|hence: )", output)
    if first is None or first.start() >= len(output) - 4000:
        return output[-4000:]
    return output[first.start():first.start() + 2750] + "\n...\n" + output[-1200:]


@contextmanager
def isolated(engine, folder, configure):
    """Compile only local code. Include the selected parameters in the cache key."""
    package = folder.resolve() if folder is not None else None
    if package:
        separate_package(package)
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="specialized-", dir=work) as tmp:
        root = Path(tmp)
        _sources(root, package, market=engine in ("market-slices", "market"))
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

        def run(*args, extra_env=None):
            result = subprocess.run([sys.executable, "-Bu", *args], env={**env, **(extra_env or {})}, cwd=root,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise ValueError(_failure(result.stdout))
            return result.stdout

        template = configure(root)
        # Key the actual frozen tree, including .hence inputs, compiler, Lean sources,
        # toolchain and build configuration. Lake still checks every import and
        # dependency trace, even on a hit. No lock spans a compiler or verifier.
        key = f"{engine}:{template}:{_digest(root)}".encode()
        previous = _seed(root, key)
        yield root, run
        # A build after explain, or a replay after a regular build, may add
        # more proof modules. Repeated explains only consume existing entries.
        if folder is not None or (engine in ("market-slices", "market") and not previous):
            _publish(root, key, previous)


def specialize(engine, source, folder, create, *, gas=False, trace=None, requests=None, cover=False):
    """The selected bytes are read by the same Lean code as the stock rule.

    Regenerate local proof hints from the independent model even on verify.
    No shipped script or module may be used as a Lean import.
    """
    import verify_three_pool as pool
    inputs = {pool.RATE: pool.bounded(source / pool.RATE, 4096)}
    if (source / pool.PUBLIC).is_file():
        inputs[pool.PUBLIC] = pool.bounded(source / pool.PUBLIC, 100000)
        inputs.update({name: pool.bounded(source / name, 4096) for name in pool.RECURRENCES})
    if not create and pool.read(folder, inputs) != inputs:
        raise ValueError("Packaged DSL differs from the selected source")

    def configure(root):
        path = root / SOURCE
        template = hashlib.sha256((path / pool.RATE).read_bytes()).hexdigest()
        for name, data in inputs.items():
            (path / name).write_bytes(data)
        return template

    with isolated(engine, folder, configure) as (_, run):
        run("backend/three_pool.py", "--write")
        flags = ["--trust", "native"] if engine == "three-pool-linked" else []
        if gas:
            # Evaluate gas certificates in the regenerated workspace too.
            flags.append("--gas")
        if trace is not None:
            flags.extend(["--replay", trace.absolute()])
        if requests is not None:
            flags.extend(["--requests", requests.absolute()])
        if cover:
            flags.append("--cover")
        output = run("scripts/hence_alpha.py", "build" if create else "verify", SOURCE,
                     folder.absolute(), "--engine", engine, *flags)
        report = json.loads(output.splitlines()[-1])
        if cover:
            from protocol_package import require_coverage
            require_coverage(report.get("coverage"))
        return report
