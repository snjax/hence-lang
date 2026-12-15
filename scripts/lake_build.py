"""Keep Lake writers out of Lean readers' .olean files, per project."""
from contextlib import ExitStack, contextmanager
from contextvars import ContextVar
import fcntl
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def _locked(command, mode, *, cwd, dependency=None, **kwargs):
    # A temporary Lake project can also rebuild its local FormalEVM dependency.
    # Deduplicate aliases and always take both locks in the same order.
    # Replays never wait for other tasks or run generators inside this scope.
    caches = {(Path(folder) / ".lake").resolve() for folder in (cwd, dependency) if folder is not None}
    with ExitStack() as stack:
        for cache in sorted(caches):
            cache.mkdir(exist_ok=True)
            # A fresh descriptor protects threads too. Close on all exits and
            # never unlink a lock with waiters. Only hold it for this process.
            lock = stack.enter_context((cache / "fem-build.lock").open("a"))
            fcntl.flock(lock, mode)
        return subprocess.run(command, cwd=cwd, **kwargs)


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


_imports = ContextVar("prebuilt_imports", default=None)


@contextmanager
def prebuilt_imports():
    """Only for independent test processes inside check.replay's frozen build."""
    token = _imports.set(lean_environment(ROOT))
    try:
        yield
    finally:
        _imports.reset(token)


def run(folder, *args, dependency=None, **kwargs):
    command = ["lake", *args]
    if args[:1] == ("build",):
        return _locked(command, fcntl.LOCK_EX, cwd=folder, dependency=dependency, **kwargs)
    if args[:2] in (("env", "lean"), ("env", "leanchecker")):
        env = _imports.get()
        if env is not None and folder == ROOT and dependency is None and "env" not in kwargs:
            return read(list(args[1:]), cwd=ROOT, env=env, **kwargs)
        return read(command, cwd=folder, dependency=dependency, **kwargs)
    return subprocess.run(command, cwd=folder, **kwargs)


def build(*modules, **kwargs):
    if _imports.get() is not None:
        if not modules or kwargs.keys() - {"stdout"}:
            raise ValueError("Expected explicit module imports inside the test suite")
        for name in modules:
            parts = name.split(".")
            if parts[0] != "FormalEVM" or not all(p.isidentifier() for p in parts):
                raise ValueError(f"Unexpected import in frozen build {name!r}")
            path = (ROOT / ".lake/build/lib/lean").joinpath(*parts).with_suffix(".olean")
            if not path.is_file():
                raise FileNotFoundError(f"Missing frozen import {path}")
        return
    return run(ROOT, "build", *modules, check=True, **kwargs)
