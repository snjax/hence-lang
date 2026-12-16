"""Regenerate schedules after changing local coefficients and loop bodies."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
import prepared


def source(body):
    return ("contract Trial { external checked test(x: Nat, y: Nat) { " + body + " } }").encode()


def cases():
    # Stack self-aliases, dead inputs, common subterms, zero/word tolerance,
    # and a setup that intentionally fails before the update on some words.
    yield "return iterate(x, 1, x, 0)"
    yield "let v = x + y let a = v let b = v return iterate(v, 2, (v + a) / b)"
    yield "let v = x + y let a = v let b = v + 1 return iterate(v, 2, (v + a) / b)"
    yield "let v = x + y let a = v let b = v + 1 return iterate(v, 2, (v * a) / b)"
    yield "let v = 0 let a = x - y return iterate(v, 255, v + a, 257)"
    yield f"let w = 7 let z = x * y return iterate(z, 33, z / w, {2**256 - 1})"
    yield "let r = x + y let b = x + 2 let a = y * 4 return iterate(r, 4, r + b / a)"
    yield "let a = x * 100000 let b = y * 100000 return iterate(a, 30, a * 100000 / (b + 100000))"
    yield "let v = x + (6 * 7) let k = y / (3 + 1) return iterate(v, 2, (v + k) / (1 + 1))"
    yield "let p = 2 + 1 let q = 3 return iterate(x, 3, (x + p) / q)"
    yield "let p = y * (2 + 1) let q = y * 3 return iterate(x, 3, (x + p) / q)"
    yield "let p = y * (2 + 2) let q = y * 3 return iterate(x, 3, (x + p) / q)"
    yield "let v = x + 0 * (5 / (2 - 2)) return iterate(v, 2, v + y)"


def claims():
    yield """import FormalEVM.IR.Checked.Prepared.Contract
open FormalEVM FormalEVM.IR.Checked
def test (raw : List Nat) (c : EVM.Bytes) (pc fail : Nat) (p : Prepared.Plan) : Bool :=
  match DSL.Source.Prepared.parse raw with
  | .error _ => false
  | .ok s => Prepared.block c pc fail s p"""
    yield checked.SETTINGS
    tests = list(map(source, cases()))
    for i, raw in enumerate(tests):
        details = prepared.describe(raw)
        block = prepared.compile_ast(details, objective=("gas", "size")[i%2], budget=400)
        if i == 1 or b"2 + 1" in raw:
            assert len(block.layout) == 1 and len(details["fixed"]) == 2
        if b"2 + 2" in raw:
            assert len(block.layout) == 2
        image = checked.Image()
        image.emit("STOP " * (0, 246, 300)[i % 3] + "fail: DEST 0 0 REVERT")
        block.emit(image, label="here", reject="fail")
        rt = image.link()
        start, reject = image.labels["here"], image.labels["fail"]
        args = f"c{i} {start} {reject} {block.plan_lean()}"
        yield f"def c{i} : EVM.Bytes := {list(rt)}"
        yield f"example : test {list(raw)} {args} = true := by decide +kernel"
        # A valid neighboring source edit must invalidate this stale schedule.
        other = tests[(i + 1) % len(tests)]
        yield f"example : test {list(other)} {args} = false := by decide +kernel"

    for body in ("let t = x + y return iterate(x, 2, x)",
                 "let x = y return iterate(x, 2, x)",
                 "let a = b let b = y return iterate(a, 2, a + b)",
                 "return iterate(k, 2, x)", "return iterate(x, 0, x)",
                 "return iterate(x, 256, x)", "return iterate(x, 255, x, y)"):
        raw = source(body)
        yield f"example : (DSL.Source.Prepared.parse {list(raw)}).toOption.isNone = true := by decide +kernel"


def main():
    prepared.build()
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        f = Path(tmp) / "PreparedTests.lean"
        f.write_text("\n".join(claims())+"\n")
        subprocess.run(["lean", "--trust=0", f], cwd=checked.ROOT, check=True,
                       env=checked.verify.environment(tmp))
    print("Kernel checked relocated setup and loop schedules, stale plans and source edits.")


if __name__ == "__main__":
    main()
