"""Check compact dispatcher geometry and deliberate corruptions in the Lean kernel."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import auto_compact


def examples(n, *, fused, masked=False, local=False, rule='zero'):
    # Include 0x5b inside every PUSH4 payload and exercise the longest chain.
    if rule == "odd":
        tags = [0x5B000001 + 2*k for k in range(n)]
    elif rule == "high":
        tags = [0xDB000002 + 2*k for k in range(n)]
    else:
        tags = [0x5B000002 + k for k in range(n)]
    arities = [(k + n - 1) % 8 for k in range(n)]
    if local:
        arities = [0 if n == 8 else 2] + list(range(1, n))
    order = list(reversed(range(n)))
    last = order[-1]
    rt, entries, starts = auto_compact.make(tags, arities, lambda *_: bytes([0]),
                                            order=order, denied=True, fused=fused, masked=masked, local=local)
    for k, arity in enumerate(arities):
        expected = (9 if local else 7) if arity and not (fused and k == last) else 0
        assert starts[k] == entries[k] + expected and rt[starts[k]] == 0
    name = f"{'Local' if local else 'Masked' if masked else 'Fused' if fused else 'Compact'}{n}{rule}"
    sizes = [4 + 32 * a for a in arities]
    start = 5 if local else (8 if rule == 'zero' else 7) if masked else 9
    reject = rt[entries[last]-2] if local or masked else rt[2]
    terminal = start + 10*(n-1)
    comparison = terminal + (5 if fused else 6)
    consume = f"decide (k = {last})" if fused else "false"
    yield f"""
namespace {name}
def code : Bytes := {list(rt)}
def entry (k : Nat) : Bucket.Method :=
  ⟨({tags} : List Nat)[k]?.getD 0, ({entries} : List Nat)[k]?.getD 0⟩
def width (k : Nat) := ({sizes} : List Nat)[k]?.getD 0
def consume (k : Nat) := {consume}
def valid (b : Bytes) (stack : Nat → Bool := consume) :=
  Auto.Compact.dispatchAt entry width stack {str(local).lower()} b {reject} {start} {order}
example : Region.reject code {reject} = true := by decide +kernel
example : valid code = true := by decide +kernel
example : valid code (fun k => !consume k) = false := by decide +kernel
example : valid (code.set {comparison} 0x14) = false := by decide +kernel
example : valid (code.set {comparison - 1} 0) = false := by decide +kernel
example : valid (code.set {terminal} 0) = false := by decide +kernel"""
    if local:
        yield "example : Region.header code = true := by decide +kernel"
        at = entries[last]-5
        for i in [at, at+1]:
            yield f"example : valid (code.set {i} 0x01) = false := by decide +kernel"
    elif masked:
        yield f"example : Auto.Compact.maskEntry code .{rule} = true := by decide +kernel"
        yield f"example : Auto.Compact.maskEntry (code.set {start-1} 0x01) .{rule} = false := by decide +kernel"
        check = f"Auto.Compact.Rule.accepts .{rule}"
        yield f"example : ({order} : List Nat).all (fun k => {check} (entry k).tag) = true := by decide +kernel"
        yield f"example : ({order+[n]} : List Nat).all (fun k => {check} (entry k).tag) = false := by decide +kernel"
        if rule != "zero":
            # A single low even selector anywhere in the ABI prevents both shifts.
            yield f"example : {check} 0x7ffffffe = false := by decide +kernel"
    else:
        yield f"example : Region.Compact.entry code {reject} = true := by decide +kernel"
    if fused and arities[last]:
        # Removing the OR, or accepting calldata one byte short, must fail.
        yield f"example : valid (code.set {comparison+5} 0x18) = false := by decide +kernel"
        yield f"example : valid (code.set {comparison+2} {sizes[last]-1}) = false := by decide +kernel"
    for k in order:
        if not (fused and k == last):
            yield f"example : Auto.Compact.gate code (entry {k}) {sizes[k]} {reject} {str(local).lower()} = true := by decide +kernel"
            if local:
                yield f"example : Auto.Compact.gate (code.set {entries[k]+4} 0x5f) (entry {k}) {sizes[k]} {reject} true = false := by decide +kernel"
    yield f"end {name}"


if __name__ == "__main__":
    subprocess.run(["lake", "build", "FormalEVM.IR.Auto.Compact"], cwd=ROOT, check=True)
    lines = ["import FormalEVM.IR.Auto.Compact", "open FormalEVM FormalEVM.IR FormalEVM.EVM",
             "set_option maxHeartbeats 2000000", "set_option linter.unusedVariables false"]
    for size in (1, 3, 8):
        for fused in (False, True):
            lines.extend(examples(size, fused=fused))
        for rule in ("zero", "odd", "high"):
            lines.extend(examples(size, fused=True, masked=True, rule=rule))
        lines.extend(examples(size, fused=True, local=True))
    try:
        auto_compact.make([1,2], [0,1], lambda *_: b"", fused=True, local=True)
    except ValueError as err:
        assert "length gate" in str(err)
    else:
        raise AssertionError("unsafe local entry without length gate")
    with TemporaryDirectory() as tmp:
        proof = Path(tmp) / "Dispatch.lean"
        proof.write_text("\n".join(lines) + "\n")
        subprocess.run(["lake", "env", "lean", "--trust=0", str(proof)], cwd=ROOT, check=True)
