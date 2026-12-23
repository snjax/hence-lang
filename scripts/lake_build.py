"""Keep Lake writers out of Lean readers' .olean files, per project."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
from contextvars import ContextVar
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


@contextmanager
def _locks(mode, cwd, dependency=None):
    # A temporary Lake project can also rebuild its local Hence dependency.
    # Deduplicate aliases and always take both locks in the same order.
    # Replays never wait for other tasks or run generators inside this scope.
    caches = {(Path(folder) / ".lake").resolve() for folder in (cwd, dependency) if folder is not None}
    with ExitStack() as stack:
        for cache in sorted(caches):
            cache.mkdir(exist_ok=True)
            # A fresh descriptor protects threads too. Close on all exits and
            # never unlink a lock with waiters. Only hold it for this process.
            lock = stack.enter_context((cache / "hence-build.lock").open("a"))
            fcntl.flock(lock, mode)
        yield


def _locked(command, mode, *, cwd, dependency=None, **kwargs):
    with _locks(mode, cwd, dependency):
        return subprocess.run(command, cwd=cwd, **kwargs)


@contextmanager
def read_process(command, *, cwd, **kwargs):
    """A single Lean reader. Reap it before unlocking, even on timeout or failed I/O."""
    with _locks(fcntl.LOCK_SH, cwd), subprocess.Popen(command, cwd=cwd, **kwargs) as proc:
        try:
            yield proc
        finally:
            if proc.poll() is None:
                proc.kill()


def read(command, **kwargs):
    """Run Lean or leanchecker against shared imports and private outputs."""
    return _locked(command, fcntl.LOCK_SH, **kwargs)


def lean_environment(cwd):
    """Resolve Lake's environment once per read-only batch, never cache results."""
    # Pass the environment directly to subprocess, including multiline values.
    # Neither a shell nor a file in the project supplies the helper code.
    dump = "import json, os; print(json.dumps(dict(os.environ)))"
    proc = read(["lake", "env", sys.executable, "-I", "-S", "-c", dump],
                cwd=cwd, check=True, stdout=subprocess.PIPE)
    return json.loads(proc.stdout)


def _import_context():
    # CLI scripts use "lake_build", backend modules use "scripts.lake_build".
    # Share the context only when both names refer to this exact file.
    other = sys.modules.get("lake_build" if __package__ else "scripts.lake_build")
    if (hasattr(other, "_imports") and
            Path(other.__file__).resolve() == Path(__file__).resolve()):
        return other._imports
    return ContextVar("prebuilt_imports", default=None)


_imports = _import_context()


@contextmanager
def prebuilt_imports():
    """Only for independent test processes inside check.replay's frozen build."""
    env = lean_environment(ROOT)
    if env.get("LEAN_PATH", "").split(os.pathsep, 1)[0] != str(ROOT / ".lake/build/lib/lean"):
        raise ValueError("Lake environment does not use the frozen Hence build")
    token = _imports.set((ROOT, env))
    try:
        yield
    finally:
        _imports.reset(token)


def _environment():
    snapshot = _imports.get()
    return snapshot[1] if snapshot is not None and snapshot[0] == ROOT else None


def using_prebuilt_imports():
    return _environment() is not None


class ReplayPool(ThreadPoolExecutor):
    """Pass only the prepared imports to workers, never another DSL request's caches."""
    def submit(self, fn, /, *args, **kwargs):
        snapshot = _imports.get()

        def run_job():
            token = _imports.set(snapshot)
            try:
                return fn(*args, **kwargs)
            finally:
                _imports.reset(token)

        return super().submit(run_job)


def run(folder, *args, dependency=None, **kwargs):
    command = ["lake", *args]
    # Global options can precede the command (e.g. --rehash --no-cache build).
    # Treat all invocations outside the environment helper as potential writers.
    if args[:1] != ("env",):
        return _locked(command, fcntl.LOCK_EX, cwd=folder, dependency=dependency, **kwargs)
    if args[:2] in (("env", "lean"), ("env", "leanchecker")):
        env = _environment()
        if env is not None and folder == ROOT and dependency in (None, ROOT) and kwargs.get("env") is None:
            kwargs["env"] = env
            return read(list(args[1:]), cwd=ROOT, dependency=dependency, **kwargs)
        return read(command, cwd=folder, dependency=dependency, **kwargs)
    return subprocess.run(command, cwd=folder, **kwargs)


def build(*modules, **kwargs):
    if using_prebuilt_imports():
        if not modules or kwargs.keys() - {"stdout"}:
            raise ValueError("Expected explicit module imports inside the test suite")
        for name in modules:
            parts = name.split(".")
            if parts[0] != "Hence" or not all(p.isidentifier() for p in parts):
                raise ValueError(f"Unexpected import in frozen build {name!r}")
            path = (ROOT / ".lake/build/lib/lean").joinpath(*parts).with_suffix(".olean")
            if not path.is_file():
                raise FileNotFoundError(f"Missing frozen import {path}")
        return
    return run(ROOT, "build", *modules, check=True, **kwargs)
