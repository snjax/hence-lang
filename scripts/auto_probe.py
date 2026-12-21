"""Find cheap counterexamples before symbolic reasoning on large quotients.

Only a kernel-checked discrepancy rejects an image here. Matching samples,
unsupported expressions and inconclusive replays all leave every ordinary
verification obligation in place.
"""
from math import gcd
import os
from pathlib import Path
import signal
import subprocess
from tempfile import TemporaryDirectory

from auto_ast import expr
from auto_bounds import MAX, wide_coefficient
from verify_fixed import ALLOWED, ROOT


class Counterexample(ValueError):
    def __init__(self, method, inputs):
        self.inputs = inputs
        super().__init__("Lean confirmed different DSL and EVM results on "
                         f"{method}({', '.join(map(str, inputs))})")


def value(tree, inputs):
    """Small, partial search heuristic. Ignore EVM effects and branch guards."""
    def visit(t, depth):
        if depth == 0:
            return None
        op = t[0]
        if op == "lit":
            return t[1]
        if op == "arg":
            return inputs[t[1]] if t[1] < len(inputs) else None
        if op not in ("add", "sub", "mul", "div", "mod"):
            return None
        x, y = visit(t[1], depth-1), visit(t[2], depth-1)
        if x is None or y is None or max(x, y).bit_length() > 512:
            return None
        if op == "add":
            return x + y
        if op == "mul":
            return x * y
        if op == "sub":
            return x - y if x >= y else None
        if y:
            return x // y if op == "div" else x % y

    return visit(tree, 12)


def boundaries(numerator, d, count):
    """Hold other factors at one. Try the closest reachable residues on
    each side of k*x+b == 0 (mod d), even for non-coprime literal rates."""
    yield (0,) * count
    ones = (1,) * count
    yield ones
    unit = value(numerator, ones)
    if unit is None:
        return
    for i in range(count):
        def vector(x):
            return ones[:i] + (x,) + ones[i+1:]
        bias = value(numerator, vector(0))
        if bias is None or unit <= bias:
            continue
        k = unit - bias
        g = gcd(k, d)
        scale = d // g
        inv = pow(k // g, -1, scale)
        for r in (0, -1):
            yield vector(((r - bias // g) * inv) % scale)
        for x in (d-1, d, d+1, MAX):
            if x <= MAX:
                yield vector(x)


def find(method, actual):
    count = len(method["inputs"])
    if (not 1 <= count <= 4 or method["inputs"] != ["uint"] * count
            or method["mutability"] != "pure" or method["body"] or method["output"] != "uint"
            or "div" not in method["result"]):
        return
    expected = expr(method["result"])
    divisor = value(expected[2], ())
    if divisor is None or divisor > MAX or not wide_coefficient(divisor):
        return
    for inputs in boundaries(expected[1], divisor, count):
        a, b = value(expected, inputs), value(actual, inputs)
        if a is not None and b is not None and a != b and max(a, b) <= MAX:
            return inputs


def replay(raw, code, index, inputs):
    """Replay the literal bytes on both semantics. No solver or native evaluation."""
    diagnostic = Path(__file__).with_name("AutoProbe.lean").read_text()
    witness = f"""
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
theorem discrepancy :
    Hence.Diagnostic.differs {list(raw)} {list(code)} {index} {list(inputs)} = true :=
  by decide +kernel
#print axioms discrepancy
"""
    return confirm(diagnostic + witness, "mulDiv")


def confirm(source, label):
    """Require a closed, kernel-checked theorem and review every reported axiom."""
    with TemporaryDirectory(dir=ROOT/".work") as tmp:
        path = Path(tmp) / "Witness.lean"
        path.write_text(source)
        command = ["lake", "env", "lean", "--trust=0", "-M1100", str(path)]
        with subprocess.Popen(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, start_new_session=True) as result:
            try:
                report, _ = result.communicate(timeout=30)
            except subprocess.TimeoutExpired as exc:
                # Lake starts Lean as its child. Bound both, including when
                # processing an externally supplied candidate during replay.
                os.killpg(result.pid, signal.SIGKILL)
                raise ValueError(f"{label} diagnostic exceeded its time budget") from exc
    report = report.strip()
    prefix = "'discrepancy' depends on axioms: ["
    return (not result.returncode and report.startswith(prefix) and report.endswith("]")
            and set(report[len(prefix):-1].split(", ")) <= ALLOWED)


def check(raw, contract, index, code, actual):
    if (len(code) > 2048 or len(raw) > 4096 or contract["scalars"]
            or contract["addresses"] or contract["invariants"]):
        return
    method = contract["methods"][index]
    inputs = find(method, actual)
    if inputs and replay(raw, code, index, inputs):
        raise Counterexample(method["name"], inputs)
