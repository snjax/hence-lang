"""Check independent ASTs, relocation, forbidden rewrites and source binding."""
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

import checked


def lean_expr(term):
    op, x, *rest = term
    if not rest:
        return f"(.{op} {x})"
    return f"(.bin .{op} {lean_expr(x)} {lean_expr(rest[0])})"


def formulas():
    x, y, z = ("arg", 0), ("arg", 1), ("arg", 2)
    pair = ("add", x, y)
    yield 2, ("mul", pair, pair)
    yield 3, ("div", ("sub", z, y), ("lit", 1 << 255))
    yield 1, ("div", x, ("lit", 0))
    yield 1, ("lit", 0)
    yield 1, ("div", x, ("lit", 256))
    yield 16, ("sub", ("arg", 15), x)
    yield 1, ("div", ("mul", x, ("add", ("lit", 300), ("lit", 1))),
              ("mul", ("lit", 8), ("lit", 100)))
    yield 2, ("div", pair, ("div", ("sub", ("lit", 11), ("lit", 2)), ("lit", 4)))
    for op, a, b in (("sub", 0, 1), ("div", 5, 0), ("mul", 1 << 255, 2),
                     ("add", 2**256 - 1, 1)):
        yield 1, ("mul", ("lit", 0), (op, ("lit", a), ("lit", b)))
    rng = Random(7919)
    for _ in range(8):
        pool = [x, y, z, ("lit", rng.randrange(256))]
        for _ in range(5):
            pool.append((rng.choice(("add", "sub", "mul", "div")), rng.choice(pool), rng.choice(pool)))
        yield 3, pool[-1]


def clauses():
    yield """import FormalEVM.IR.Checked.Contract
open FormalEVM.IR.Checked
example : accepts (.arg 0)
    [.dup 1,.const 0 0,.swap 1,.calc .div false,.pop] (inputs 1) = false := by decide +kernel
example : accepts (.bin .div (.arg 0) (.arg 1))
    [.quotient] (inputs 2) = false := by decide +kernel
example : accepts (.bin .div (.arg 0) (.lit 0))
    [.const 0 0,.swap 1,.quotient] (inputs 1) = false := by decide +kernel
example : accepts (.bin .sub (.arg 1) (.arg 0))
    [.calc .sub true] (inputs 2) = false := by decide +kernel"""
    yield checked.SETTINGS
    for n, (arity, term) in enumerate(formulas()):
        image = checked.Image()
        if n % 3 == 2:
            image.emit("STOP " * 258)
        elif n % 3 == 1:
            image.emit("STOP")
        image.emit("fail: DEST 0 0 REVERT")
        block = checked.compile_ast(arity, term, budget=200)
        block.emit(image, label="math", reject="fail")
        code = image.link()
        names = image.labels
        claim = (f"{names['math']} {names['fail']} {arity} "
                 f"{lean_expr(term)} {block.plan_lean()}")
        yield f"def c{n} : FormalEVM.EVM.Bytes := {list(code)}"
        yield f"example : check c{n} {claim} = true := by decide +kernel"
        yield f"example : check (c{n}.set {len(code)-1} 0) {claim} = false := by decide +kernel"

    # A legal source edit with identical selector and parameter names.
    raw = b"contract Value { external checked f(x: Nat, y: Nat) = (x + y) / 17 }"
    package = checked.propose(raw, checked.describe(raw))
    meter = checked.loads(package["meter.json"])
    rt = list(bytes.fromhex(package["runtime.hex"]))
    params = f"{rt} {meter['selector']} {meter['successFrame']} {checked.hint(package['plan.json'])}"
    named = b"let sum = x + y let scale = 2 * 9 - 1 return sum / scale"
    def block(body):
        return raw.replace(b"= (x + y) / 17", b"{ " + body + b" }")

    assert checked.propose(block(named), checked.describe(block(named))) == package
    yield f"example : validates {list(block(named))} {params} = true := by decide +kernel"
    for invalid in (b"let x = y return x", b"let a = a return a",
                    b"let a = y let a = x return a", b"let a = x / 0 return (x + y) / 17",
                    b"return x return y", b"let a = y", b"let a = y return z",
                    b"let a0 = x " + b" ".join(f"let a{i+1} = a{i} + a{i}".encode()
                                               for i in range(11)) + b" return a11"):
        yield f"example : (FormalEVM.DSL.Checked.parse {list(block(invalid))}).toOption.isNone = true := by decide +kernel"
    changed = block(named.replace(b"2 * 9", b"2 * 8"))
    yield f"example : validates {list(changed)} {params} = false := by decide +kernel"
    for data in (raw, raw.replace(b'17', b'16'), raw.replace(b'+', b'-'),
                 raw.replace(b'checked', b'pure'), raw.replace(b'y: Nat', b'x: Nat')):
        yield f"example : validates {list(data)} {params} = {str(raw == data).lower()} := by decide +kernel"
    for term, valid in ((b"((9 * 4 - 1) / 2)", True), (b"(17 / 0)", False),
                        (b"(17 + (0 - 1))", False), (b"(17 + x)", False),
                        (b"(17 + 0 * (" + str(2**256 - 1).encode() + b" + 1))", False)):
        src = raw.replace(b"17", term)
        yield f"example : validates {list(src)} {params} = {str(valid).lower()} := by decide +kernel"
        if valid:
            details = checked.describe(src)
            assert checked.propose(src, details) == package
            base = checked.propose(src, details, optimize=False)
            assert len(base["runtime.hex"]) > len(package["runtime.hex"])
            assert checked.loads(base["meter.json"])["successFrame"] > meter["successFrame"]
            rt = list(bytes.fromhex(base["runtime.hex"]))
            fee = checked.loads(base["meter.json"])["successFrame"]
            baseline = f"{rt} {meter['selector']} {fee} {checked.hint(base['plan.json'])}"
            yield f"example : validates {list(src)} {baseline} = true := by decide +kernel"


def main():
    checked.build()
    with TemporaryDirectory(dir=checked.WORK) as folder:
        file = Path(folder) / "Checks.lean"
        file.write_text("\n".join(clauses()) + "\n")
        subprocess.run(["lean", "--trust=0", file], cwd=checked.ROOT,
                       env=checked.verify.environment(folder), check=True)
    print("Kernel checked fresh schedules, offsets, guards, bytes and source substitutions.")


if __name__ == "__main__":
    main()
