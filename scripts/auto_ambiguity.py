"""Check counterexamples to uniqueness and feasibility against the approved DSL."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from auto_probe import confirm
from auto_ast import expr
from auto_spec import quote, seq, term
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


def refute(raw, parsed, row):
    """A missed sample is just a hint. Prove that *all* post-states fail."""
    method, (inputs, fixed) = row
    args = [number(v) for v in inputs]
    invs = parsed["ast"]["contract"]["invariants"]
    if not invs or not fixed:
        return
    expressions = [expr(i["holds"]["predicate"]) for i in invs]
    rendered = seq(".holds " + term(e) for e in expressions)
    facts = [f"h{i}" for i in range(len(fixed))]
    unpack = "have h0 := fixed" if len(fixed) == 1 else f"obtain ⟨{', '.join(facts)}⟩ := fixed"
    proof = f"""import {MODULE}
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Hence.DSL Hence.DSL.Diagnostic
theorem discrepancy : Impossible {list(raw)} {quote(method)} {args} := by
  apply refute (invs := {rendered}) (fixed := {assignment(fixed)})
  · first | decide +kernel | fail "invalid input facts"
  · intro t fixed valid
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at fixed valid
    {unpack}
    simp [Invariant.holdsAt, Expr.eval, bind, Option.bind, pure, {', '.join(facts)}] at valid
    all_goals omega
#print axioms discrepancy
"""
    if confirm(proof, "state feasibility"):
        call = f"{method}({', '.join(map(str, args))})"
        values = ", ".join(f"{k} = {v}" for k, v in fixed)
        return (f"Impossible transition. Lean confirmed that {call} passes its guards "
                f"as the first call by the deployer (0x10000).\n"
                f"  {values}\n"
                "No final state satisfies the updates and invariants. "
                "Check the accounting equations and rounding rules.")


def diagnose(raw, parsed):
    if len(raw) > 4096 or b"?" not in raw or "constructor" in parsed:
        return
    try:
        (ROOT / ".work").mkdir(exist_ok=True)
        pair, missed = search(raw)
        if pair:
            return explain(raw, pair)
        if missed:
            return refute(raw, parsed, missed)
    except (KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError):
        # An inconclusive probe must never replace the original diagnostic.
        return


@contextmanager
def diagnosing(raw, parsed):
    """Only for failed builds. No effect on package verification."""
    try:
        yield
    except (ValueError, SystemExit) as original:
        if isinstance(original, SystemExit) and not original.code:
            raise
        message = diagnose(raw, parsed)
        if message:
            raise ValueError(f"{message}\nCompiler reported {original}") from original
        raise
