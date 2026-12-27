#!/usr/bin/env python3
"""Two builds of a source give the same bytes and hints.

    python3 -B scripts/test_core_repeat.py [FILE.hence ...]

Python goes through a set in another order in each process. Where the compiler lets such an order decide, a published
hash cannot be repeated. So each source is compiled in several processes with different orders, in each way that a build
can ask for. Nothing is proved. Without FILE: all sources in tests/core and examples that the compiler accepts.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
from core import Rejected, specification

SEEDS = 1, 2, 3
COMPILE = """
from hashlib import sha256
import json, sys
from types import SimpleNamespace
from backend.core import codegen, ir, upgrade
name, folder = sys.argv[1:]
version = json.load(open(f"{folder}/{name}"))
for label, clock, options in (("plain", None, dict(packing=False)), ("clock", 64, dict(packing=False)), ("packed", None, dict(packing=True)),
                              ("runs", None, dict(packing=False, runs=2000, search=True)),
                              ("slots", None, dict(packing=True, fixed=False))):
    try:
        program, places = upgrade.lower(version, None, clock)
        # What another contract consists of does not matter here.
        library = {x: SimpleNamespace(creation=bytes(100)) for x in codegen.children(program)}
        out = codegen.compile(program, codegen.Options(**options), places=places, library=library)
        said = out.creation, out.runtime, json.dumps(out.hints).encode()
    except ir.IRError as exc:
        said = str(exc).encode(),
    print(label, *(sha256(x).hexdigest()[:16] for x in said))
"""


def compiled(name, folder, seed):
    done = subprocess.run([sys.executable, "-B", "-c", COMPILE, name, folder], cwd=ROOT, env=os.environ | {"PYTHONHASHSEED": str(seed)},
                          capture_output=True, text=True)
    return done.stdout if done.returncode == 0 else f"fails: {done.stderr.strip().splitlines()[-1]}"


def differences(outputs):
    """The ways to build that do not always give the same."""
    rows = [x.splitlines() for x in outputs]
    return sorted({row.split()[0] for x in rows for row in set(x) ^ set(rows[0])})


def control():
    """An order that comes from a set has to be found."""
    text = "print('plain', *{'reserve', 'accrued', 'owner', 'total', 'price'})"
    said = [subprocess.run([sys.executable, "-c", text], env=os.environ | {"PYTHONHASHSEED": str(s)}, capture_output=True, text=True).stdout for s in SEEDS]
    assert differences(said) == ["plain"], "the seeds change nothing, so this test would find nothing"


def main(files):
    control()
    files = [Path(f).resolve() for f in files] or sorted([*(ROOT / "tests/core").rglob("*.hence"), *(ROOT / "examples").rglob("*.hence")])
    with TemporaryDirectory() as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
        def read(i):
            try:
                Path(folder, str(i)).write_text(specification(files[i], "--version"))
                return str(i)
            except (Rejected, ValueError):
                return None                     # refused on purpose, or only a part of a source
        names = [x for x in pool.map(read, range(len(files))) if x]
        work = [(x, seed) for x in names for seed in SEEDS]
        said = dict(zip(work, pool.map(lambda job: compiled(job[0], folder, job[1]), work)))
    wrong = 0
    for x in names:
        if differ := differences([said[x, seed] for seed in SEEDS]):
            wrong += 1
            print(f"{files[int(x)].relative_to(ROOT) if files[int(x)].is_relative_to(ROOT) else files[int(x)]}: {', '.join(differ)} differ from build to build")
    broken = sum(said[x, SEEDS[0]].startswith("fails") for x in names)
    print(f"{len(names)} sources in {len(SEEDS)} processes each: {wrong} give other bytes or hints from build to build, {broken} cannot be compiled alone")
    return bool(wrong or not names)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
