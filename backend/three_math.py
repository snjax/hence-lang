"""Relocatable checked integer solvers for the historical three-asset pool."""
import argparse
from dataclasses import dataclass
import re

if __package__:
    from .checked import ADVANCE, GUARDS, Iteration, checked, compile_loop, rounded_product
    from .generate import Image, jumpdests
    from .regions import image as linked_image
else:
    from checked import ADVANCE, GUARDS, Iteration, checked, compile_loop, rounded_product
    from generate import Image, jumpdests
    from regions import image as linked_image


SUM = "DUP2 DUP2 ADD! DUP4 SWAP1 ADD!"
D_INIT = """
    SWAP4 3 MUL! DUP5 DUP2 MUL! SWAP1 1 SWAP1 SUB!
    SWAP2 3 MUL! SWAP3 3 MUL! SWAP4 3 MUL! SWAP5 255 SWAP1
"""
# [d, k, u, v, a, b, c] -> [next, d, k, u, v, a, b, c]
D_STEP = """
    DUP1 DUP1 MUL! DUP6 SWAP1 DIV! DUP2 SWAP1 MUL! DUP7 SWAP1 DIV!
    DUP2 SWAP1 MUL! DUP8 SWAP1 DIV!
    DUP1 3 MUL! DUP5 ADD! DUP3 DUP7 MUL! DUP3 4 MUL! SWAP1 ADD!
    SWAP2 POP DUP3 SWAP1 MUL! DIV!
"""
Y_INIT = """
    SWAP2 3 MUL! DUP2 DUP4 ADD!
    SWAP3 3 MUL! DUP5 DUP1 MUL! DIV!
    SWAP2 3 MUL! SWAP1 SWAP2 DUP5 SWAP1 MUL! DIV!
    DUP2 3 MUL! DUP5 DUP3 MUL! DIV!
    SWAP1 POP SWAP1 DUP4 DIV! SWAP1 SWAP2 ADD! 255 DUP4
"""
# [y, k, b, c, d] -> [next, y, k, b, c, d]
Y_STEP = """
    DUP1 DUP1 MUL! DUP5 SWAP1 ADD!
    DUP2 2 MUL! DUP5 SWAP1 ADD! DUP7 SWAP1 SUB! SWAP1 DIV!
"""
CLEAN4 = "SWAP4 POP POP POP POP SWAP1 JUMP"
CLEAN6 = "SWAP6 POP POP POP POP POP POP SWAP1 JUMP"


@dataclass(frozen=True)
class Update:
    source: bytes
    iteration: Iteration

    @classmethod
    def compile(cls, source, desc, *, invariant, optimize=True, budget=12000):
        """Use the AST proposal from scripts.checked.describe(source, solver=True)."""
        order = (0, 3, 4, 5, 1, 2) if invariant else (0, 1, 2, 3)
        if desc["limit"] != 255 or desc["epsilon"] != 1 or desc["arity"] != len(order):
            raise ValueError("incompatible coefficient list or solver stopping rule")
        return cls(source, compile_loop(len(order), desc["ast"], 255, order=order,
                                        optimize=optimize, budget=budget))

    def lean(self):
        return f"⟨{list(self.source)},{self.iteration.plan_lean()}⟩"


def emit_d(image, *, reject="reject", label="getD", update=None):
    """[x, y, z, amp, ret, ...] -> [D, ...] at ret. Inputs are scaled reserves."""
    image.emit(f"{label}: DEST {checked(SUM, reject)} DUP1 @{label}.init JUMPI {CLEAN4}")
    image.emit(f"{label}.init: DEST {checked(D_INIT, reject)}")
    if update is None:
        image.emit(f"{label}.loop: DEST {checked(D_STEP, reject)} {ADVANCE} @{label}.loop JUMPI {CLEAN6}")
    else:
        update.iteration.emit_loop(image, label=label+".loop", reject=reject)


def emit_y(image, *, reject="reject", label="solveY", update=None):
    """[x, z, amp, D, ret, ...] -> [y, ...]. Keep retained coins in index order."""
    image.emit(f"{label}: DEST {checked(Y_INIT, reject)}")
    if update is None:
        image.emit(f"{label}.loop: DEST {checked(Y_STEP, reject)} {ADVANCE} @{label}.loop JUMPI {CLEAN4}")
    else:
        update.iteration.emit_loop(image, label=label+".loop", reject=reject)


def emit_ramp(image, *, reject="reject", label="ramp", live_only=False):
    """[initial, future, t0, t1, time, ret, ...] -> [amp, ...] at ret."""
    if not live_only:
        image.emit(f"{label}: DEST DUP5 DUP5 GT @{label}.live JUMPI SWAP1 {CLEAN4}")
    image.emit(f"{label}.live: DEST SWAP4 DUP3 SWAP1 {checked('SUB!', reject)}")
    image.emit(f"SWAP2 SWAP1 SWAP3 SUB SWAP2 DUP1 DUP5 LT @{label}.up JUMPI")
    image.emit(f"DUP4 SUB {checked('MUL!', reject)} DIV SWAP1 SUB SWAP1 JUMP")
    image.emit(f"{label}.up: DEST DUP4 SWAP1 SUB {checked('MUL!', reject)} DIV SWAP1 ADD SWAP1 JUMP")


def emit_quote(image, *, output=None, fee_denominator=10**10, fee_bias=0, precision=10**18, unit=10**12, reject="reject", d="getD", y="solveY"):
    """[x,y,z,amp,fee,i,j,dx,ret,...] -> [dy,...]. Raw reserves, distinct i,j < 3.
    gross omits fee and returns scaled output before fees. All preserve memory.
    Emit both solvers separately to share them with the other operations.
    """
    p, rate = precision, unit * precision
    # Both quotes and exchange use this single checked block on the
    # normalized reserve difference. Keep the legacy stand-alone helper.
    adjustment = "1 SWAP1 SUB!" if output is None else output.body(reject)
    for suffix in ("", "Underlying"):
        quote, gross = "getDy"+suffix, "gross"+suffix
        price = f"{unit} 1" if suffix else f"{rate} {p}"
        sell = "" if suffix else f"{p} SWAP1 DIV"
        buy = "" if suffix else f"{p} SWAP1 MUL!"
        image.emit(f"{quote}: DEST @{quote}.pay DUP8 SWAP8 SWAP5 SWAP3 SWAP1")
        image.emit(f"SWAP7 SWAP4 SWAP2 SWAP6 SWAP9 SWAP6 @{gross} JUMP")
        image.emit(checked(f"""
            {quote}.pay: DEST SWAP1 {price} DUP3 PICK SWAP1 POP SWAP1 {buy} DIV
            DUP1 SWAP2 SWAP1 {rounded_product(fee_bias)} {fee_denominator} SWAP1 DIV SWAP1 SUB! SWAP1 JUMP
            {gross}: DEST SWAP6 {price} DUP7 PICK SWAP1 MUL! {sell} SWAP6 @scaled JUMP
        """, reject))
    image.emit(checked(f"""
        scaled: DEST
        {p} DUP1 DUP3 MUL! DUP2 SWAP1 DIV SWAP2 POP
        {rate} DUP1 DUP5 MUL! DUP3 SWAP1 DIV SWAP4 POP
        DUP5 MUL! DUP2 SWAP1 DIV SWAP4 POP POP
        @coordinates DUP5 DUP5 DUP5 DUP5 @{d} JUMP
        coordinates: DEST
        DUP6 DUP4 DUP6 1 DUP4 EQ PICK DUP4 DUP3 PICK SWAP1 POP DUP9 SWAP1 ADD!
        DUP8 DUP5 DUP7 1 DUP4 EQ PICK DUP5 DUP3 PICK SWAP1 POP
        DUP9 DUP9 ADD 3 SUB DUP1 DUP7 DUP9 1 DUP4 EQ PICK DUP7 DUP3 PICK SWAP1 POP
        DUP4 DUP2 DUP12 DUP5 LT PICK DUP2 DUP6 DUP13 DUP6 LT PICK
        @difference SWAP13 POP SWAP8 POP SWAP8 POP POP POP SWAP9 POP POP SWAP5 POP POP
        @{y} JUMP
        difference: DEST SWAP1 SUB! {adjustment} SWAP1 JUMP
    """, reject))


def binding(namespace, labels, *, reject="reject", d="getD", y="solveY", window=False,
            updates=None, runtime=None):
    """Bind both checkers to the final byte array under namespace.code."""
    if not re.fullmatch(r"Hence(?:\.[A-Za-z][A-Za-z0-9_]*)+", namespace):
        raise ValueError("expected a Hence module namespace")
    pc, start, out, bad = (labels[k] for k in (d, d+".init", y, reject))
    if any(type(n) is not int or not 0 <= n < 24576 for n in (pc, start, out, bad)):
        raise ValueError("invalid solver location")
    check = "verify_regions destinations" + (" from regionStart" if window else "") + " using"
    code_import = f"import {namespace}.Code"
    embedded = ""
    if runtime is not None:
        if not isinstance(runtime, bytes):
            raise ValueError("expected a linked byte string")
        code_import = ""
        embedded = (linked_image(runtime, min(pc, out)) if window else
                    f"def code : EVM.Bytes := {list(runtime)}\n\n")
        embedded += f"theorem destinations : EVM.jumpdests code = {jumpdests(runtime)} := by decide +kernel\n\n"
    if updates is not None:
        inv, new_y = updates
        defs = ("Auto.test, IR.Checked.Loop.check, IR.Checked.label, IR.Checked.Within.advance, "
                "IR.Checked.Within.check, IR.Checked.finish")
        return f"""import Hence.ThreePool.Math.Auto
{code_import}

namespace {namespace}
open Hence.ThreePool.Math
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

{embedded}def invUpdate : IR.Checked.Loop.Update := {inv.lean()}
def outUpdate : IR.Checked.Loop.Update := {new_y.lean()}

theorem checkInv : checkD code {pc} {start} {bad} (Auto.test invUpdate) = true := by
  {check} checkD, initD, {defs}
theorem checkOut : checkY code {out} {bad} (Auto.test outUpdate) = true := by
  {check} checkY, {defs}

theorem compiled : Auto.Certified code {pc} {start} {out} {bad} invUpdate outUpdate :=
  Auto.certify checkInv checkOut

end {namespace}
"""
    return f"""import Hence.IR.Checked.Cursor
import Hence.ThreePool.Math
{code_import}

namespace {namespace}
open Hence.ThreePool.Math
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

{embedded}theorem checkInv : checkD code {pc} {start} {bad} = true := by
  {check} checkD, initD, loop, advance
theorem checkOut : checkY code {out} {bad} = true := by
  {check} checkY, loop, advance

end {namespace}
"""


def sample(updates=None):
    """Four calldata words and a fifth nonzero word to select the y solver."""
    image = Image()
    image.emit("42 @reply 96 LOAD 64 LOAD 32 LOAD 0 LOAD 128 LOAD @solveY JUMPI")
    inv, out = updates or (None, None)
    emit_d(image, update=inv)
    emit_y(image, update=out)
    image.emit("reply: DEST 0 STORE 42 XOR @reject JUMPI 32 0 RETURN")
    image.emit("reject: DEST 0 0 REVERT")
    return image.link(), image.labels


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    code, labels = sample()
    print(code.hex())
    print(labels)
