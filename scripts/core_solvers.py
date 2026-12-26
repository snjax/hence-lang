"""Find a Python with the solvers of the Core engine.

    python3 -B scripts/core_solvers.py    print it, or say what is missing and how to install it

Lean starts Z3 while it looks for proofs. Without it Lean would go on alone,
take much longer and leave conditions of correct contracts open. So the programs
of the engine call `find` first and stop if there is no such Python. The versions
are those of requirements-solvers.txt, because another version can give other
answers.

HENCE_SOLVER_PYTHON names the Python. Without it these are tried in turn: the one
that runs the program, the environment .work/solvers of this checkout, and the
installations of the npm package.
"""
from functools import lru_cache
from importlib.metadata import PackageNotFoundError, version
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PINS = ROOT / "requirements-solvers.txt"
OWN = ".work/solvers"


def anew():
    """What to do about a damaged engine that npm/hence.cjs has unpacked, or None for a checkout."""
    if not re.fullmatch("[0-9a-f]{64}", ROOT.name):
        return None
    return f"The engine in {ROOT} may be damaged. Remove that folder, and the next command unpacks and compiles it anew"


def lacks():
    """What keeps the Python that runs this from serving the engine, or None."""
    for line in PINS.read_text().splitlines():
        name, wanted = line.split("==")
        try:
            found = version(name)
        except PackageNotFoundError:
            return f"has no {name}"
        if found != wanted:
            return f"has {name} {found} instead of {wanted}"
    import cvc5
    terms = cvc5.TermManager()
    solver = cvc5.Solver(terms)
    solver.assertFormula(terms.mkFalse())
    if not solver.checkSat().isUnsat():
        return "has a cvc5 that gives a wrong answer"
    import solver_server
    if [solver_server.answer(f"(assert {x})") for x in ("true", "false")] != ["sat", "unsat"]:
        return "has a Z3 that gives a wrong answer"
    return None


@lru_cache(None)
def refused(python):
    """Why this Python cannot serve the engine, or None."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    try:
        run = subprocess.run([python, "-B", __file__, "--probe"], cwd=ROOT, env=env, text=True, capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return f"does not start: {exc}"
    if run.returncode == 0 and run.stdout == "ready\n":
        return None
    return run.stdout.strip() or (run.stderr.strip().splitlines() or [f"ends with exit code {run.returncode}"])[-1]


def cache():
    """The folder that the engine has for itself in the home of the user, and whether nobody else can write there."""
    xdg = os.environ.get("XDG_CACHE_HOME", "")
    folder = Path(xdg if os.path.isabs(xdg) else Path.home() / ".cache") / "hence"
    return folder, folder.is_dir() and not folder.is_symlink() and folder.stat().st_uid == os.getuid() and not folder.stat().st_mode & 0o022


def installed():
    """The Python of each installation of the npm package, the newest first. See npm/hence.cjs."""
    folder, private = cache()
    if not private:
        return []
    return [str(p) for p in sorted(folder.glob("[0-9a-f]*/python/bin/python3.12"), key=lambda p: -p.parents[2].stat().st_ctime)]


def find():
    """The Python with the solvers. Programs that this one starts get it as HENCE_SOLVER_PYTHON."""
    named = os.environ.get("HENCE_SOLVER_PYTHON")
    choices = [named] if named else [sys.executable, str(ROOT / OWN / "bin/python3"), *installed()]
    for python in choices:
        if refused(python) is None:
            os.environ["HENCE_SOLVER_PYTHON"] = python
            return python
    if anew():
        raise SystemExit(f"{Path(sys.argv[0]).stem}: the Python of the engine cannot be used ({refused(choices[0])}). {anew()}")
    raise SystemExit(
        f"{Path(sys.argv[0]).stem}: the engine needs Z3 and cvc5 in the versions of {PINS.name}, but "
        f"{'HENCE_SOLVER_PYTHON, ' if named else ''}{choices[0]}{',' if named else ''} {refused(choices[0])}. Install them"
        f"{' and unset HENCE_SOLVER_PYTHON' if named else ''}:\n"
        f"  cd {ROOT} && python3 -m venv {OWN} && {OWN}/bin/pip install -r {PINS.name}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--probe"]:
        why = lacks()
        print(why or "ready")
        raise SystemExit(bool(why))
    print(find())
