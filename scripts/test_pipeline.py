"""Kernel regression for portable multi-stage schedules and edited methods."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import pipeline


def source(body):
    return ("contract Trial { external checked test(x: Nat, y: Nat) { " + body + " } }").encode()


def cases():
    yield "let v = iterate(x, 1, x, 0) return v"
    yield "let v = iterate(x, 1, x) let w = iterate(v, 4, v + x + y) return w + y"
    yield "let v = iterate(x, 1, x) let w = iterate(v, 4, v + x * y) return w + y"
    yield ("let m = x * 255 let n = m let v = iterate(x, 2, x + m + n, 15) "
           "let w = iterate(v, 4, v + x + m) let z = iterate(w, 3, w - y) return z / m + v")


def claims():
    yield """import FormalEVM.IR.Checked.Pipeline.Contract
open FormalEVM FormalEVM.IR.Checked
def test (raw : List Nat) (c : EVM.Bytes) (pc fail : Nat) (p : Pipeline.Plan) : Bool :=
  match DSL.Source.Pipeline.parse raw with
  | .error _ => false
  | .ok s => Pipeline.block c pc fail s p"""
    yield checked.SETTINGS
    tests = list(map(source, cases()))
    for i, raw in enumerate(tests):
        details = pipeline.describe(raw)
        block = pipeline.compile_ast(details, objective=("gas", "size")[i%2], budget=400)
        image = checked.Image()
        image.emit("STOP " * (0, 246, 300)[i % 3] + "fail: DEST 0 0 REVERT")
        block.emit(image, label="test", reject="fail")
        rt = image.link()
        start, reject = image.labels["test"], image.labels["fail"]
        bound = block.bind(image.labels, label="test")
        assert checked.pipeline_hint(checked.dumps(bound.steps)) == bound.plan_lean()
        args = f"c{i} {start} {reject} {bound.plan_lean()}"
        yield f"def c{i} : EVM.Bytes := {list(rt)}"
        yield f"example : test {list(raw)} {args} = true := by decide +kernel"
        other = tests[(i + 1) % len(tests)]
        yield f"example : test {list(other)} {args} = false := by decide +kernel"

    for body in ("let v = iterate(x, 1, x) return y", "let v = iterate(x, 1, v) return v",
                 "let v = iterate(x, 1, x) let x = v return x",
                 "let v = iterate(y, 1, y) let w = iterate(v, 0, v) return w",
                 "let v = iterate(x, 1, x) let w = iterate(v, 1, v) return w + z"):
        raw = source(body)
        yield f"example : (DSL.Source.Pipeline.parse {list(raw)}).toOption.isNone = true := by decide +kernel"


def main():
    pipeline.build()
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        f = Path(tmp) / "PipelineTests.lean"
        f.write_text("\n".join(claims())+"\n")
        subprocess.run(["lean", "--trust=0", f], cwd=checked.ROOT, check=True,
                       env=checked.verify.environment(tmp))
    print("Kernel checked pipeline relocation, stale continuations and source edits.")


if __name__ == "__main__":
    main()
