"""Relocate bounded loops, reprove fresh update bodies and test untrusted hints."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import checked
from test_checked import formulas, lean_expr


def claims():
    yield """import FormalEVM.IR.Checked.Solver
open FormalEVM.IR.Checked
-- Logical parameter 1 is at physical index 2 because index 1 is private.
example : Loop.keep 1 (.arg 1) [.dup 3] = true := by decide +kernel
example : Loop.keep 1 (.arg 1) [.dup 2] = false := by decide +kernel
-- Correct top value, lost or modified counter / fixed arguments.
example : Loop.keep 1 (.arg 0) [.dup 1,.swap 2,.swap 1] = false := by decide +kernel
example : Loop.keep 1 (.arg 0) [.swap 2,.pop,.dup 2] = false := by decide +kernel"""
    yield checked.SETTINGS
    for i, (arity, expr) in enumerate(formulas()):
        if arity == 16:
            expr = ("arg", 0)  # maximum arity, sixteen POPs in cleanup
        limit = (1, 2, 99, 255)[i % 4]
        eps = (0, 1, 2, 255, 256, 1 << 255, 2**256-1)[i % 7]
        image = checked.Image()
        image.emit("STOP " * (0, 247, 301)[i % 3])
        image.emit("fail: DEST 0 0 REVERT")
        loop = checked.compile_loop(arity, expr, limit, epsilon=eps, budget=200)
        loop.emit(image, label="do", reject="fail")
        rt = image.link()
        pc, fail = image.labels["do"], image.labels["fail"]
        args = f"{pc} {fail} {arity} {limit} {lean_expr(expr)} {loop.plan_lean()} {eps}"
        yield f"def c{i} : FormalEVM.EVM.Bytes := {list(rt)}"
        yield f"example : Loop.block c{i} {args} = true := by decide +kernel"
        changed = args.rsplit(" ", 1)[0] + " " + str(eps ^ 1)
        yield f"example : Loop.block c{i} {changed} = false := by decide +kernel"
        # Alter both short and wide encodings of the back edge.
        back = len(rt) - arity - 5
        yield f"example : Loop.block (c{i}.set {back} 0) {args} = false := by decide +kernel"

    raw = b"contract Test { external checked f(x: Nat, p: Nat) = iterate(x, 9, x + p) }"
    package = checked.propose(raw, checked.describe(raw, solver=True))
    meter = checked.loads(package["meter.json"])
    rt = bytes.fromhex(package["runtime.hex"])
    args = f"{list(rt)} {meter['selector']} 9 {checked.hint(package['plan.json'])}"
    def block(text):
        return raw.replace(b"x + p", b"{ " + text + b" }")
    for source in (block(b"let n = x + p return n"), block(b"let n = x let m = n + p return m")):
        assert checked.describe(source, solver=True) == checked.describe(raw, solver=True)
        yield f"example : Solver.validates {list(source)} {args} = true := by decide +kernel"
    for body in (b"let x = p return x", b"let n = n + p return n", b"let n = x / 0 return x + p",
                 b"let n = x let n = n + p return n", b"let n = x + p", b"return x + p return p",
                 b"let a0 = x " + b" ".join(f"let a{i+1} = a{i} + a{i}".encode()
                                              for i in range(12)) + b" return a12"):
        source = block(body)
        yield f"example : (FormalEVM.DSL.Checked.Solver.parse {list(source)}).toOption.isNone = true := by decide +kernel"
    for src in (raw, raw.replace(b"9", b"10"), raw.replace(b"9", b"256"),
                raw.replace(b"9", b"0"), raw.replace(b"(x, 9", b"(p, 9"),
                raw.replace(b"+", b"-"), raw.replace(b"checked", b"pure"),
                raw.replace(b"p)", b"p, 0)"), raw.replace(b"p)", b"p, 12)"),
                raw.replace(b"p)", b"p, " + str(2**256).encode() + b")")):
        ok = str(src == raw).lower()
        yield f"example : Solver.validates {list(src)} {args} = {ok} := by decide +kernel"


def main():
    checked.build()
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        f = Path(tmp) / "SolverTests.lean"
        f.write_text("\n".join(claims())+"\n")
        subprocess.run(["lean", "--trust=0", f], cwd=checked.ROOT, check=True,
                       env=checked.verify.environment(tmp))
    print("Kernel checked loop hints, labels, bounds and edited solver sources.")


if __name__ == "__main__":
    main()
