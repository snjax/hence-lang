"""Kernel regression for portable multi-stage schedules and edited methods."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import checked_update
import pipeline


def source(body):
    return ("contract Trial { external checked test(x: Nat, y: Nat) { " + body + " } }").encode()


def cases():
    yield "let v = iterate(x, 1, x, 0) return v"
    yield "let v = iterate(x, 1, x) let w = iterate(v, 4, v + x + y) return w + y"
    yield "let v = iterate(x, 1, x) let w = iterate(v, 4, v + x * y) return w + y"
    yield ("require x != y let z = pick(x, y, 0, x) let v = iterate(z, 2, z + x) "
           "require v != 5 return v")
    yield ("let v = iterate(y, 1, y) let a = pick(x, v, v, 3) "
           "let b = pick(x, 0, 0, v) return a + b")
    yield ("let m = x * 255 let n = m let v = iterate(x, 2, x + m + n, 15) "
           "let w = iterate(v, 4, v + x + m) let z = iterate(w, 3, w - y) return z / m + v")
    # 255 is also the first tentative internal return address marker.
    yield ("let m = x * (256 - 1) let v = iterate(x, 2, x + m) "
           "let w = iterate(v, 4, v + (2 * 5)) return w / (3 + 1) + m")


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
        if b"(256 - 1)" in raw:
            marker, first = block.links[0]
            assert marker != 255 and ("const", 255) in first.setup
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

    for body in ("let v = iterate(x, 1, x) return y",
                 "let v = iterate(x, 1, x) let a = pick(v, 1, 2) return a",
                 "let v = iterate(x, 1, x) let a = pick(v, 1, 2, 3, 4) return a",
                 "require x ! = y let v = iterate(x, 1, x) return v",
                 "require x = y let v = iterate(x, 1, x) return v", "let v = iterate(x, 1, v) return v",
                 "let v = iterate(x, 1, x) let x = v return x",
                 "let v = iterate(y, 1, y) let w = iterate(v, 0, v) return w",
                 "let v = iterate(x, 1, x) let w = iterate(v, 1, v) return w + z"):
        raw = source(body)
        yield f"example : (DSL.Source.Pipeline.parse {list(raw)}).toOption.isNone = true := by decide +kernel"


    selection = source("require x != y let v = iterate(y, 2, y) "
                       "let a = pick(x, v, y + 1, y + 2) require a != 4 return a")
    yield f"def selection := (DSL.Source.Pipeline.parse {list(selection)}).toOption"
    for x, y, result in [(0,3,3), (1,1,None), (1,3,None), (1,0,1), (2,1,3), (3,1,None),
                         (0,(1<<256)-1,None), ((1<<256)-1,0,None)]:
        rendered = "none" if result is None else f"some {result}"
        yield f"example : (selection.bind (·.eval [{x},{y}])) = {rendered} := by decide +kernel"


def check_update():
    checked_update.build()
    raw = b"""contract Balances {
      state x: Nat
      state y: Nat
      external checked credit(a: Nat) {
        let fee = a * (300 + 1) / (8 * 100)
        x = x + (a - fee)
        y = y + fee
        return fee
      }
    }"""
    literal = raw.replace(b"(300 + 1) / (8 * 100)", b"301 / 800")
    details = checked_update.describe(raw)
    package = checked_update.propose(details)
    assert package == checked_update.propose(checked_update.describe(literal))
    assert len(package["runtime.hex"]) < len(checked_update.propose(details, optimize=False)["runtime.hex"])
    checked_update.check(raw, package)


def main():
    pipeline.build()
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        f = Path(tmp) / "PipelineTests.lean"
        f.write_text("\n".join(claims())+"\n")
        subprocess.run(["lean", "--trust=0", f], cwd=checked.ROOT, check=True,
                       env=checked.verify.environment(tmp))
    check_update()
    print("Kernel checked pipeline relocation, stale continuations, source edits and folded updates.")


if __name__ == "__main__":
    main()
