"""What the driver says about many sources at once, as far as it can say it without a proof.

`read` starts Lean once for all of them, so hundreds take a few seconds. `compiled` then runs the build of scripts/core.py
up to the point where the proof would begin. A message is therefore the one that a user gets from `hence build`.
"""
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [p for p in (str(ROOT), str(ROOT / "scripts"), str(ROOT / "untrusted")) if p not in sys.path]
import core
import core_explain


def read(paths, option="--version"):
    """For each source what scripts/core_spec.lean prints with --version or --properties, or the refusal of the reader."""
    paths = [Path(p).resolve() for p in paths]
    if not paths:
        return {}
    out, err, code = core.lean("--run", ROOT / "scripts/core_spec.lean", option, "--json", *paths)
    rows = [json.loads(line) for line in out.splitlines()]
    if code not in (0, 1) or len(rows) != len(paths):
        raise RuntimeError(f"core_spec.lean read {len(rows)} of {len(paths)} sources: {err.strip() or out[-500:]}")
    return {path: refused(path, row) if row.get("ok") is False else row for path, row in zip(paths, rows)}


def refused(path, row):
    """The same refusal as `specification` in scripts/core.py makes of the text form."""
    file = "" if Path(row["source"]) == path else f"{row['source']}: "
    return core.Rejected("source", f"{file}line {row['line']}: {row['message']}", line=row["line"])


def compile_only(path, versions, old=None):
    """The lines of the refusal, or None if there is bytecode. `versions` has what `read` found for this source and for `old`, the
    source of the version that it replaces, which gets a package first."""
    real, checked = core.specification, core.verify

    def known(p, *how):
        if Path(p) not in versions or how not in ((), ("--version",)):
            return real(p, *how)
        return json.dumps(versions[Path(p)] if how else versions[Path(p)]["host"])

    core.specification, core.verify = known, lambda *_, **__: {"methods": [], "example": None, "storage": {}, "engraved": {}}
    try:
        with TemporaryDirectory(prefix="hence-quick-") as tmp:
            if old:
                core.build(old, Path(tmp) / "old", core.BLOCK)
            core.build(path, Path(tmp) / "package", core.BLOCK, callees=[(old, Path(tmp) / "old")] if old else ())
    except core.Rejected as exc:
        return said(exc)
    finally:
        core.specification, core.verify = real, checked
    return None


def said(exc):
    return "\n".join(core_explain.rejection(exc))


def states(path):
    """Whether this is a file for `hence prove`."""
    return re.search(r"^\s*property\b", Path(path).read_text(), re.M) is not None


def outcomes(paths, jobs=4, about=None, alone=()):
    """For each source the lines of its refusal, or None if it compiles. A file of properties is only read: those that have one,
    or those in `about`. A contract that replaces another version is compiled with a package of it, except those in `alone`."""
    paths = [Path(p).resolve() for p in paths]
    about = [p for p in paths if (states(p) if about is None else p in about)]
    found = read([p for p in paths if p not in about])
    out = {path: said(row) if isinstance(row, core.Rejected) else None for path, row in read(about, "--properties").items()}
    out |= {path: said(row) for path, row in found.items() if isinstance(row, core.Rejected)}
    rest = [path for path in found if path not in out]
    if rest:
        with TemporaryDirectory(prefix="hence-quick-") as tmp, ProcessPoolExecutor(min(jobs, len(rest))) as pool:
            olds = {}
            for k, path in enumerate(rest):
                if (upgrade := found[path]["upgrade"]) and path not in alone:
                    olds[path] = Path(tmp).resolve() / f"{k}.hence"
                    olds[path].write_text(core.ending(core.joined(path), upgrade["from"]))
            earlier = read(olds.values())
            tasks = [({p: v for p, v in ((path, found[path]), (olds.get(path), earlier.get(olds.get(path)))) if p}, olds.get(path)) for path in rest]
            out |= zip(rest, pool.map(compile_only, rest, *zip(*tasks), chunksize=1))
    return out
