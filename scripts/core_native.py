#!/usr/bin/env python3
"""Compile the tactics of the Core engine, so that the search for a proof runs faster.

  python3 -B scripts/core_native.py            build Hence/Core with Lake, then the library
  python3 -B scripts/core_native.py --only     only the library, from the last build

Lean interprets the tactics of a module that it imports. Lake has already written each
module as C, and the compiler that ships with Lean turns these files into one library.
Every program of the engine loads it, and the report then says "tactics": "compiled". With
`--tactics interpreted` no C compiler takes part. That is several times slower. The library also runs the
native checks of a proof and not only the search for it, so docs/trust.md names the compiler.

The name of the library holds two hashes. The first is over the version of Lean, the
options and every C file below Hence.Core that the engine imports. The second is over the
library itself. If either differs, the library is not loaded.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import core_stop

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / ".lake/build/ir"
FOLDER = ROOT / ".lake/build/native"
# Everything that scripts/core.py, scripts/core_property.py and scripts/core_theorem.py import, and the commands of a file with theorems.
ROOTS = ("Hence.Core.Certify", "Hence.Core.Spec.Import", "Hence.Core.Spec.Prove", "Hence.Core.Spec.Carry",
         "Hence.Theory", "Hence.Core.Theory.Audit", "Hence.Core.Theory.Refuted", "Hence.Core.Theory.Kept")
OPTIONS = "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC"
# Set it to "interpreted" and no library takes part.
SWITCH = "HENCE_CORE_TACTICS"


def modules():
    """The C files of the engine by module, together with what they import. Lean lists the imports in each file."""
    found, todo = {}, [m for m in ROOTS if file(m).is_file()]
    while todo:
        name = todo.pop()
        if name in found:
            continue
        found[name] = code = file(name).read_bytes()
        line = next(x for x in code.split(b"\n", 4) if x.startswith(b"// Imports: "))
        todo += [x for x in line.decode().split() if x.split(".")[0] == "Hence"]
    return found


def file(module):
    return CODE / f"{module.replace('.', '/')}.c"


@cache
def lean():
    """The version of Lean in this project, with its commit and platform."""
    return subprocess.run(["lean", "--version"], cwd=ROOT, capture_output=True, check=True).stdout


def digest(*parts):
    total = sha256()
    for x in parts:
        total.update(b"%d:" % len(x) + x)
    return total.hexdigest()[:32]


def key(found):
    return digest(lean(), " ".join(OPTIONS).encode(), *(x for name in sorted(found) for x in (name.encode(), found[name])))


def current():
    """The library that belongs to the compiled engine, or None."""
    if os.environ.get(SWITCH) == "interpreted":
        return None
    try:
        found = modules()
        for path in FOLDER.glob(f"core-{key(found)}-*.so") if found else ():
            if path.stem.rsplit("-", 1)[1] == digest(path.read_bytes()):
                return path
    except (OSError, StopIteration, subprocess.CalledProcessError):
        pass
    return None


running = set()  # the compilers at work


def compiler(*args):
    # LEAN_CC would name another compiler than the one that ships with Lean.
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    run = core_stop.output(["leanc", *map(str, args)], running, cwd=ROOT, env=env)
    if run.returncode:
        raise RuntimeError(run.stderr.strip()[-2000:] or f"leanc ended with exit code {run.returncode}")


def build(jobs):
    """Compile what has changed and link everything. Returns the library."""
    found = modules()
    if not found:
        raise RuntimeError("the engine is not compiled")
    objects = FOLDER / "objects"
    objects.mkdir(parents=True, exist_ok=True)
    parts = {name: objects / f"{digest(lean(), ' '.join(OPTIONS).encode(), found[name])}.o" for name in found}
    with TemporaryDirectory(dir=FOLDER, prefix="tmp-") as tmp:
        def one(name):
            source, target = Path(tmp) / f"{name}.c", Path(tmp) / f"{name}.o"
            # A copy, since Lake may write the original again in the meantime.
            source.write_bytes(found[name])
            compiler("-c", *OPTIONS, "-o", target, source)
            target.replace(parts[name])

        # Start with the long ones.
        missing = sorted((n for n in found if not parts[n].is_file()), key=lambda n: -len(found[n]))
        with ThreadPoolExecutor(jobs) as pool:
            try:
                list(pool.map(one, missing))
            except BaseException:
                pool.shutdown(wait=False, cancel_futures=True)
                for run in list(running):   # the pool would wait for them
                    core_stop.end(run)
                raise
        # The names of all objects do not fit into one command on every system.
        listed, target = Path(tmp) / "objects", Path(tmp) / "core.so"
        listed.write_text("".join(f'"{parts[name]}"\n' for name in sorted(found)))
        compiler("-shared", "-o", target, f"@{listed}")
        library = FOLDER / f"core-{key(found)}-{digest(target.read_bytes())}.so"
        target.replace(library)
    for old in {*FOLDER.glob("core-*.so"), *objects.iterdir()} - {library, *parts.values()}:
        old.unlink(missing_ok=True)
    for old in FOLDER.glob("tmp-*"):    # of a run that was killed or lost its power, and not of one that works beside this
        if time.time() - old.stat().st_ctime > 86400:
            shutil.rmtree(old, ignore_errors=True)
    return library, len(missing)


def program(script):
    """The program of a Lean file in scripts/, linked with the library, or None. `lean --run` does the same, but it maps all of Lean twice,
    which takes several seconds. The names say where everything stands, so a copy of this folder links its own."""
    library = current()
    if library is None:
        return None
    root = Path(subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip())
    source = ROOT / f"scripts/{script}.lean"
    path = FOLDER / f"{script}-{digest(source.read_bytes(), str(library).encode(), str(root).encode())}"
    if path.is_file():
        return path
    try:
        with TemporaryDirectory(dir=FOLDER, prefix="tmp-") as tmp:
            code, target = Path(tmp) / "main.c", Path(tmp) / "program"
            env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")} | {"LEAN_PATH": str(ROOT / ".lake/build/lib/lean")}
            run = core_stop.output(["lean", "-c", str(code), str(source)], cwd=ROOT, env=env)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            compiler("-O2", "-o", target, code, library, f"-L{root}/lib/lean", "-lleanshared", f"-Wl,-rpath,{root}/lib/lean", "-rdynamic")
            target.replace(path)
    except (OSError, RuntimeError):
        return None
    for old in set(FOLDER.glob(f"{script}-*")) - {path}:
        old.unlink(missing_ok=True)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--only", action="store_true", help="do not start Lake")
    parser.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1), metavar="N", help="default: %(default)s")
    args = parser.parse_args()
    if not args.only:
        # Entry modules such as Hence.Theory can live outside the Core tree.
        names = sorted(set(ROOTS) | {".".join(p.relative_to(ROOT).with_suffix("").parts)
                                     for p in (ROOT / "Hence/Core").rglob("*.lean")})
        if code := subprocess.run(["lake", "build", *names], cwd=ROOT).returncode:
            return code
    if path := current():
        print(f"core_native: {path.relative_to(ROOT)} is up to date")
        return 0
    if shutil.which("leanc") is None:
        print("core_native: leanc is missing, so the tactics stay interpreted. Proofs take longer, nothing else changes.", file=sys.stderr)
        return 1
    try:
        path, count = build(args.jobs)
    except (OSError, RuntimeError) as exc:
        print(f"core_native: the tactics stay interpreted, which is slower and changes nothing else: {exc}", file=sys.stderr)
        return 1
    print(f"core_native: {path.relative_to(ROOT)}, {count} modules compiled")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
