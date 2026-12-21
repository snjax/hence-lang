"""Explain a failed synthesis with two independently checked source transitions."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from auto_probe import confirm
from auto_spec import quote, seq
import lake_build
from verify_fixed import ROOT

MODULE = "Hence.DSL.Property.Ambiguity"


def search(raw):
    """Keep the exact source from discovery even if the input file changes."""
    lake_build.build(MODULE, stdout=subprocess.DEVNULL)
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        path = Path(tmp) / "source.hence"
        path.write_bytes(raw)
        command = ["lean", "-M1100", "--run", "scripts/FindAmbiguity.lean", str(path)]
        result = lake_build.read(command, cwd=ROOT, env=lake_build.lean_environment(ROOT),
                                 timeout=20, check=True, text=True, capture_output=True)
        return json.loads(result.stdout)


def number(n):
    if type(n) is not int or n < 0 or n.bit_length() > 512:
        raise ValueError("invalid diagnostic value")
    return n


def assignment(pairs):
    return seq(f"({quote(k)}, {number(v)})" for k, v in pairs)


def explain(raw, candidate):
    """Require the values shown to the developer in the statement of the proof."""
    method, (inputs, (field, (left, right))) = candidate
    args = [number(v) for v in inputs]
    x, y = number(dict(left)[field]), number(dict(right)[field])
    proof = f"""import {MODULE}
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Hence.DSL.Diagnostic
theorem discrepancy : Ambiguous {list(raw)} {quote(method)} {args} {quote(field)} {x} {y} :=
  sound (x := {assignment(left)}) (y := {assignment(right)})
    (by first | decide +kernel | fail "invalid witness")
#print axioms discrepancy
"""
    if confirm(proof, "state uniqueness"):
        call = f"{method}({', '.join(map(str, args))})"
        return (f"Ambiguous specification. Lean confirmed two valid states after {call} "
                f"as the first call by the deployer (0x10000).\n"
                f"  {field} = {x} or {field} = {y}\n"
                f"Constrain {field} so the same call determines a single result.")


def diagnose(raw, parsed):
    if len(raw) > 4096 or b"?" not in raw or "constructor" in parsed:
        return
    try:
        (ROOT / ".work").mkdir(exist_ok=True)
        candidate = search(raw)
        if candidate:
            return explain(raw, candidate)
    except (KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError):
        # An inconclusive probe must never replace the original diagnostic.
        return


@contextmanager
def diagnosing(raw, parsed):
    """Only for failed build/explain. No effect on package verification."""
    try:
        yield
    except (ValueError, SystemExit) as original:
        if isinstance(original, SystemExit) and not original.code:
            raise
        message = diagnose(raw, parsed)
        if message:
            raise ValueError(f"{message}\nCompiler reported {original}") from original
        raise
