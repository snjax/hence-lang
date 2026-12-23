"""Check counterexamples to uniqueness, feasibility and storage width against the DSL."""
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

PROPERTY = "Hence.DSL.Property.Ambiguity"
MODULE = "Hence.Automation.Ambiguity"
PROBE_TIMEOUT = 20
WIDTH = Path(__file__).with_name("FindWidth.lean")


def search(raw, *, wide=None):
    """Keep the exact source from discovery even if the input file changes."""
    lake_build.build(MODULE if wide is None else PROPERTY, stdout=subprocess.DEVNULL)
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        path = Path(tmp) / "source.hence"
        path.write_bytes(raw)
        script = ["scripts/FindAmbiguity.lean", str(path)] if wide is None else [str(WIDTH), str(path), *wide]
        command = ["lean", "-M1100", "--run", *script]
        result = lake_build.read(command, cwd=ROOT, env=lake_build.lean_environment(ROOT),
                                 timeout=PROBE_TIMEOUT, check=True, text=True, capture_output=True)
        return json.loads(result.stdout)


def number(n, bits=512):
    if type(n) is not int or n < 0 or n.bit_length() > bits:
        raise ValueError("invalid diagnostic value")
    return n


def assignment(pairs):
    return seq(f"({quote(k)}, {number(v)})" for k, v in pairs)


def render_call(c):
    name, args = c
    args = [number(v, 256) for v in args]
    return f"({quote(name)}, {args})", f"{name}({', '.join(map(str, args))})"


def prefix(prior):
    if prior is None:
        return "none", "constructor()"
    step, label = render_call(prior)
    return f"(some {step})", f"constructor() → {label}"


def origin(prior, path, call):
    if prior is None:
        return "as the first call by the deployer (0x10000)."
    return f"on this DSL path by the deployer (0x10000).\n  {path} → {call}"


def width_message(raw, wide, row):
    """Include every displayed fact in a fresh replay of the literal source."""
    prior, path = prefix(row["prior"])
    request, label = render_call(row["request"])
    reached = row["reached"] is True
    before, field, value = row["before"], row["field"], number(row["value"], 1024)
    witness = (f"⟨{str(reached).lower()}, {prior}, {assignment(before)}, "
               f"{request}, {quote(field)}, {value}⟩")
    proof = WIDTH.read_text() + f"""
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Hence.DSL.Diagnostic.Width
theorem discrepancy : confirms {list(raw)} {seq(map(quote, wide))} {witness} = true :=
  by first | decide +kernel | fail "invalid storage width witness"
#print axioms discrepancy
"""
    if confirm(proof, "storage width"):
        origin = (f"Lean verified the DSL path {path} → {label} for the deployer (0x10000)." if reached else
                  f"Lean verified {label} by 0x10000 from a state satisfying the invariants. "
                  "Reachability from the constructor is unconfirmed.")
        entry = ", ".join(f"{k} = {v}" for k, v in before)
        bits = 512 if field in wide else 256
        return (f"Storage width exceeded. {origin}\n  Entry state {entry}.\n"
                f"  The next {field} = {value} needs {value.bit_length()} bits. "
                f"The proposed layout provides {bits} bits.")


def width(raw, parsed, package):
    """Only inspect a failed build with a complete direct or two-word layout."""
    if package is None or len(raw) > 4096 or "constructor" in parsed:
        return
    from verify_auto import checked_image
    try:
        contract = parsed["ast"]["contract"]
        if (not 1 <= len(contract["scalars"]) <= 8 or len(contract["methods"]) > 8
                or contract["addresses"] or contract["fields"] or contract.get("relations")
                or contract.get("transient") or (package / "source.hence").read_bytes() != raw):
            return
        effects = (rule["clause"]["write"]["effect"] for m in contract["methods"]
                   for rule in m["body"] if "write" in rule["clause"])
        if not any("credit" in e or "assign" in e for e in effects):
            return
        image = checked_image(package, parsed)
        if image.packing or image.derived:
            return
        wide = sorted(image.wide)
        if row := search(raw, wide=wide):
            return width_message(raw, wide, row)
    except (KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError):
        return


def explain(raw, candidate, prior=None):
    """Require the values shown to the developer in the statement of the proof."""
    method, (inputs, (field, (left, right))) = candidate
    args = [number(v, 256) for v in inputs]
    setup, path = prefix(prior)
    x, y = number(dict(left)[field]), number(dict(right)[field])
    proof = f"""import {PROPERTY}
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Hence.DSL.Diagnostic
theorem discrepancy : Ambiguous {list(raw)} {quote(method)} {args} {quote(field)} {x} {y} {setup} :=
  sound (x := {assignment(left)}) (y := {assignment(right)})
    (by first | decide +kernel | fail "invalid witness")
#print axioms discrepancy
"""
    if confirm(proof, "state uniqueness"):
        call = f"{method}({', '.join(map(str, args))})"
        return (f"Ambiguous specification. Lean confirmed two valid states after {call} "
                f"{origin(prior, path, call)}\n"
                f"  {field} = {x} or {field} = {y}\n"
                f"Constrain {field} so the same call determines a single result.")


def refute(raw, parsed, row, prior=None):
    """A missed sample is just a hint. Prove that *all* post-states fail."""
    method, (inputs, fixed) = row
    args = [number(v, 256) for v in inputs]
    setup, path = prefix(prior)
    invs = parsed["ast"]["contract"]["invariants"]
    if not invs or not fixed:
        return
    expressions = [expr(i["holds"]["predicate"]) for i in invs]
    rendered = seq(".holds " + term(e) for e in expressions)
    facts = [f"h{i}" for i in range(len(fixed))]
    unpack = "have h0 := fixed" if len(fixed) == 1 else f"obtain ⟨{', '.join(facts)}⟩ := fixed"
    proof = f"""import {PROPERTY}
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Hence.DSL Hence.DSL.Diagnostic
theorem discrepancy : Impossible {list(raw)} {quote(method)} {args} {setup} := by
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
                f"{origin(prior, path, call)}\n"
                f"  {values}\n"
                "No final state satisfies the updates and invariants. "
                "Check the accounting equations and rounding rules.")


def eligible(raw):
    return len(raw) <= 4096 and b"?" in raw


def discover(source, indexed, announce):
    """Read the ordinary profile first. A probe can fail without losing that profile."""
    from verify_fixed import run
    run(ROOT, "build", "Hence.Automation.Discovery", MODULE)
    command = ["lean", "-M1100", "--run", "scripts/Explain.lean", str(source)]
    if indexed:
        command.append("--indexed")
    with lake_build.read_process(command, cwd=ROOT, env=lake_build.lean_environment(ROOT),
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True) as proc:
        first = proc.stdout.readline()
        try:
            info = json.loads(first)
        except ValueError as exc:
            raise SystemExit(first or "Lean produced no contract profile") from exc
        # Factory/indexed fallbacks have different semantics. They are never
        # direct Auto profiles and must pass normal engine selection first.
        if info.get("engine") != "auto" or "constructor" in info["candidate"]["parsed"]:
            extra, _ = proc.communicate()
            if proc.returncode or extra:
                raise SystemExit(extra or "Lean failed during profile selection")
            return info
        announce(info)
        # A failed optional probe is inconclusive. Never retry it in
        # another Lean process, and never let it replace the profile.
        info["probe"] = (None, None, None)
        try:
            result, _ = proc.communicate("probe\n", timeout=PROBE_TIMEOUT)
            if proc.returncode == 0:
                row = json.loads(result)
                if isinstance(row, list) and len(row) == 3:
                    info["probe"] = row
        except (OSError, ValueError, subprocess.SubprocessError):
            pass
        return info


def diagnose(raw, parsed, *, probe=None):
    if not eligible(raw) or "constructor" in parsed:
        return
    try:
        (ROOT / ".work").mkdir(exist_ok=True)
        pair, missed, prior = search(raw) if probe is None else probe
        if pair:
            return explain(raw, pair, prior)
        if missed:
            return refute(raw, parsed, missed, prior)
    except (KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError):
        # An inconclusive probe must never replace the original diagnostic.
        return


@contextmanager
def diagnosing(raw, parsed, package=None):
    """Only for failed builds. No effect on package verification."""
    try:
        yield
    except (ValueError, SystemExit) as original:
        if isinstance(original, SystemExit) and not original.code:
            raise
        message = diagnose(raw, parsed) or width(raw, parsed, package)
        if message:
            raise ValueError(f"{message}\nCompiler reported {original}") from original
        raise
