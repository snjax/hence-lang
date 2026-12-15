"""Serialize only Lake builds that write the same project's artifacts."""
import fcntl
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def run(folder, *args, **kwargs):
    command = ["lake", *args]
    if args[:1] != ("build",):
        return subprocess.run(command, cwd=folder, **kwargs)
    # Targets can share transitive .oleans. Lock the project, not each target.
    # A fresh descriptor per invocation also protects threads in one process.
    # Closing releases the lock on failure. Never unlink a lock with waiters.
    cache = Path(folder) / ".lake"
    cache.mkdir(exist_ok=True)
    with (cache / "fem-build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return subprocess.run(command, cwd=folder, **kwargs)


def build(*modules, **kwargs):
    return run(ROOT, "build", *modules, check=True, **kwargs)
