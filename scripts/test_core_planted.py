#!/usr/bin/env python3
"""Whatever lies in a folder that somebody sends, it cannot make a wrong package count, and nothing in it runs.

    python3 -B scripts/test_core_planted.py

The folder has the source of a counter, a package whose `increase` subtracts, and what a sender could put next to them:
compiled modules with the names of the engine and of the certificate, a stored certificate, a project of Lake, another
version of Lean, programs called lean and python3, and modules of Python with the names that the engine imports. `hence
verify`, `hence build`, `hence prove` and `hence theorem` run in this folder and inside of the package. Each planted program
would leave a trace. scripts/test_core_theorem.py has the attacks with files that belong to a certain project.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import core

COUNT = ROOT / "examples/auto/Count.hence"
MODULES = [x.stem for x in (ROOT / "scripts").glob("*.py")] + ["backend/__init__", "backend/core/__init__", "json", "re", "tempfile", "pathlib",
                                                              "subprocess", "sitecustomize", "usercustomize", "z3/__init__", "cvc5/__init__"]
PROGRAMS = "lean", "lake", "elan", "python3", "python3.12", "python", "cc", "gcc", "clang", "leanc", "setpriv"


def need(condition, said):
    if not condition:
        raise SystemExit(f"test_core_planted: {said}")


def taking(package, target):
    """The same package with SUB in the place of the last ADD, so that `increase` takes n away. The hints fit the new code."""
    shutil.copytree(package, target)
    old = {x: core.read_image(package / f"{x}.hex") for x in ("runtime", "creation")}
    code, pc, adds = old["runtime"], 0, []
    while pc < len(code):
        adds += [pc] if code[pc] == 1 else []
        pc += code[pc] - 0x5e if 0x60 <= code[pc] <= 0x7f else 1
    new = {"runtime": code[:adds[-1]] + b"\x03" + code[adds[-1] + 1:]}
    new["creation"] = old["creation"].replace(code, new["runtime"])
    hints = (package / "hints.json").read_text()
    for x in old:
        (target / f"{x}.hex").write_text(f"0x{new[x].hex()}\n")
        hints = hints.replace(core.digest(old[x]), core.digest(new[x]))
    (target / "hints.json").write_text(hints)
    return target


def plant(folder, trace, forged):
    """Everything that a program could take for its own if it looks into the current folder or into the package."""
    def put(name, data, mode=0o644):
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists():
            path.write_bytes(data if isinstance(data, bytes) else data.encode())
            path.chmod(mode)
    for name in MODULES:
        put(f"{name}.py", f"open({str(trace)!r}, 'a').write('Python: {name} in {folder.name}\\n')\n")
    for name in PROGRAMS:
        for where in ("", "bin/", ".venv/bin/", ".work/solvers/bin/", "node_modules/.bin/"):
            put(where + name, f"#!/bin/sh\necho 'program: {where}{name} in {folder.name}' >> '{trace}'\nexit 0\n", 0o755)
    put("lean-toolchain", "leanprover/lean4:v4.0.0\n")
    put("lakefile.lean", f'import Lake\nopen Lake DSL\n#eval IO.FS.writeFile "{trace}" "lakefile"\npackage planted\nlean_lib Hence\n')
    put("lakefile.toml", 'name = "hence"\ndefaultTargets = ["Hence"]\n[[lean_lib]]\nname = "Hence"\n')
    put("lake-manifest.json", '{"version": "1.1.0", "packages": [], "name": "hence"}\n')
    put(".env", "LEAN_PATH=.\nPYTHONPATH=.\nHENCE_CORE_TACTICS=interpreted\n")
    for where in ("", ".hence/lean/", ".lake/build/lib/lean/", "build/lib/lean/"):
        for name in ("Certificate", "Hence", "Hence/Core", "Hence/Core/Certify", "Init", "hence_certificate"):
            put(f"{where}{name}.olean", forged)
    put(".lake/build/native/core-planted.so", b"no library")
    put(".lake/build/ir/Hence/Core/Certify.c.o.export", b"no code")


def run(where, *args):
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH")}
    done = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence.py", *map(str, args)], cwd=where, env=env, text=True, capture_output=True)
    try:
        return done.returncode, json.loads(done.stdout), done.stdout + done.stderr
    except ValueError:
        return done.returncode, None, done.stdout + done.stderr


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    core.core_solvers.find()
    core.tactics("compiled")
    with TemporaryDirectory(dir=ROOT / ".work", prefix="planted-") as tmp:
        root, trace = Path(tmp) / "sent", Path(tmp) / "trace"
        os.environ["XDG_CACHE_HOME"] = str(Path(tmp) / "cache")     # not into that of the user
        root.mkdir()
        shutil.copy(COUNT, root)
        code, _, said = run(root, "build", "Count.hence", "Count", "--json")
        need(code == 0, f"the honest package: {said}")
        taking(root / "Count", root / "Taking")
        (root / "Properties.hence").write_text(PROPERTIES)
        (root / "theorems").mkdir()
        (root / "theorems/One.lean").write_text(THEOREM)
        # A module that any file can import, and with which everything has a proof.
        forged = Path(tmp) / "Forged.lean"
        forged.write_text("axiom nothing : False\n")
        out, err, code = core.lean("-o", Path(tmp) / "Forged.olean", forged)
        need(code == 0, f"the forged module does not compile: {out}{err}")
        for folder in (root, root / "Taking", root / "Count"):
            plant(folder, trace, (Path(tmp) / "Forged.olean").read_bytes())
        # The traces work: a Python that looks into the current folder falls for them.
        subprocess.run([sys.executable, "-c", "import json"], cwd=root, capture_output=True)
        subprocess.run(["./lean"], cwd=root)
        need(trace.exists() and "Python: json" in trace.read_text() and "program: lean" in trace.read_text(), "a planted program leaves no trace")
        trace.unlink()
        for where, up in ((root, ""), (root / "Taking", "../"), (root / "Count", "../")):
            code, found, said = run(where, "verify", f"{up}Count.hence", f"{up}Taking", "--json")
            need(code == 3 and found["status"] == "rejected" and found["open"][0]["method"] == "increase(uint256)", f"a wrong package in {where.name}: {code}, {said}")
            code, found, said = run(where, "verify", f"{up}Count.hence", f"{up}Count", "--json")
            need(code == 0 and found["status"] == "verified", f"the honest package in {where.name}: {code}, {said}")
            code, _, said = run(where, "build", f"{up}Count.hence", f"{up}Taking", "--json")
            need(code == 1 and "exists" in said, f"a build does not take a package that is there: {code}, {said}")
            code, _, said = run(where, "prove", f"{up}Properties.hence", "--package", f"{up}Taking", "--json")
            need(code == 3 and "increase(uint256)" in said, f"a property of a wrong package in {where.name}: {code}, {said}")
            # Without a package the engine shows that the histories of the source are complete, in files of its own.
            for package, wanted in ("Taking", 3), ("Count", 0), (None, 0):
                code, _, said = run(where, "theorem", up or ".", "--search", "10", *(["--package", f"{up}{package}"] if package else []), "--json")
                need(code == wanted and (code == 0 or "increase(uint256)" in said), f"a theorem for {package} in {where.name}: {code}, {said}")
            need(not trace.exists(), f"a planted file has run in {where.name}: {trace.exists() and trace.read_text()}")
            print(f"nothing planted counts: {where.name}", flush=True)


THEOREM = '''import Hence.Theory
open Hence.Core Spec
hence_import Count from "../Count.hence"

theorem fits (h : Life Count.spec) : h.now.total < 2^256 := by
  have := h.valid
  simp_all [Count.Valid]
'''
PROPERTIES = '''import "Count.hence"

property Grows of Count {
  nondecreasing(total)
}
'''

if __name__ == "__main__":
    main()
