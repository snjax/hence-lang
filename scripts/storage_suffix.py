"""Lift acyclic EVM storage continuations, including both sides of local branches.

The inferred effect is a candidate for subsequent comparison with a layout.
Lean checks each basic block, the edges (including the jump destinations),
stack effects and all responses to static mode and insufficient gas.
"""
import re
from segments import BREAKS, boundaries, segment


def names(n):
    return ["x" * (k + 1) for k in range(n)]


def lift(code, start, width, *, limit=128):
    if not 0 <= width <= 1024:
        raise ValueError("invalid stack depth")
    pcs = tuple(boundaries(code))
    if pcs[-1] != len(code):
        raise ValueError("truncated PUSH")
    following = dict(zip(pcs, pcs[1:]))
    frames, fees, blocks = {}, {}, []
    budget = limit

    def walk(pc, args, state, seen, written, indent):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise ValueError("too many continuation paths")
        if pc not in following or pc in seen:
            raise ValueError(f"invalid or cyclic continuation at {pc}")
        seen = seen | {pc}
        op = code[pc]
        proof = []

        def line(text):
            proof.append(indent + text)

        def add(price, after):
            return f"(Writer.Budget.add {price} {after})"

        def tail(at, values, st, changed, price):
            result, bill, steps = walk(at, values, st, seen, changed, indent)
            return result, add(price, bill), proof + steps

        if op == 0:
            if not written:
                raise ValueError("writer path ends before first SSTORE")
            line("exact Writer.Reaches.stop (by decide +kernel)")
            return state, "⟨0,0⟩", proof
        if op == 0x54:
            if not args:
                raise ValueError("SLOAD underflow")
            key, *rest = args
            line("refine Writer.Reaches.prepend (IR.Region.load (by decide +kernel) (by simp)) ?_")
            gas = f"Storage.sloadCost ({state}.warm {key})"
            return tail(pc+1, [f"({state}.current {key})", *rest], f"({state}.touch {key})",
                        written, f"⟨{gas},{gas}⟩")
        if op == 0x55:
            if len(args) < 2:
                raise ValueError("SSTORE underflow")
            key, value, *rest = args
            if not written:
                line("by_cases ro : e.static = true")
                line("· rw [ite_eq_left ro]")
                line("  exact Writer.Reaches.violation (by decide +kernel) ro")
                line("rw [ite_eq_right ro]")
                line("have writable := Bool.eq_false_iff.mpr ro")
            line("refine Writer.Reaches.prepend (IR.Region.store (by decide +kernel) writable (by simp)) ?_")
            gas = f"IR.Region.price {state} e {key} {value}"
            return tail(pc+1, rest, f"({state}.store e {key} {value})",
                        True, f"⟨{gas},max 2301 ({gas})⟩")
        if op in BREAKS:
            raise ValueError(f"unsupported effect {op:#x} at {pc}")
        end = pc
        while end in following and code[end] not in BREAKS:
            jump = code[end] in (0x56, 0x57)
            end = following[end]
            if jump:
                break
        block = f"part{len(blocks)}"
        blocks.append(segment(block, pc, end, " ".join(names(len(args))), ["*"],
                              code=code, frames=frames, fees=fees))
        price = f"⟨{fees[block]},{fees[block]}⟩"
        dest, stack = frames[block]

        def instantiate(text):
            return re.sub(r"\b(x+)\b", lambda m: args[len(m[0])-1], text)

        values = [instantiate(v) for v in stack]
        holes = " _" * len(args)
        line(f"refine Writer.Reaches.prepend (Writes.{block} i e _{holes} m) ?_")
        if str(dest).isdecimal():
            return tail(int(dest), values, state, written, price)
        match = re.fullmatch(r"if (.+) then (\d+) else (\d+)", dest)
        if not match:
            raise ValueError("indirect branch")
        pred, left, right = match.groups()
        pred = instantiate(pred)
        # The condition can be input-dependent. Prove both sides with
        # the same storage and frame, even for a branch before the first store.
        line(f"by_cases branch{pc} : {pred}")
        effects, bills = [], []
        for target, test in ((left, "left"), (right, "right")):
            line(f"· simp only [ite_eq_{test} branch{pc}]")
            result, bill, steps = walk(int(target), values, state, seen, written, indent + "  ")
            effects.append(result)
            bills.append(bill)
            proof.extend(steps)
        bill = add(price, f"(if {pred} then {bills[0]} else {bills[1]})")
        return f"(if {pred} then {effects[0]} else {effects[1]})", bill, proof

    expr, bill, steps = walk(start, names(width), "s", set(), False, "  ")
    return "\n".join(blocks), expr, bill, "\n".join(steps)


def render(namespace, code, start, width, *, code_import=None):
    blocks, effect, meter, proof = lift(code, start, width)
    args = names(width)
    cases = "\n".join(f"  rcases xs with _|⟨{x},xs⟩ <;> simp at len" for x in args)
    if not args:
        cases = "  simp at len"
    return f"""-- Generated by scripts/storage_suffix.py
import {code_import or namespace + '.Code'}
import FormalEVM.Proof.Blocks
import FormalEVM.IR.Auto.Writer

namespace {namespace}
open EVM IR.Auto
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Writes
{blocks}
end Writes

set_option linter.unusedVariables false in
def storageEffect (i : Input) (e : Storage.Env) (s : Storage.State) : List Nat → Storage.State
  | [{','.join(args)}] => {effect}
  | _ => s

set_option linter.unusedVariables false in
def storageBudget (i : Input) (e : Storage.Env) (s : Storage.State) : List Nat → Writer.Budget
  | [{','.join(args)}] => {meter}
  | _ => ⟨0,0⟩

attribute [local irreducible] EVM.read EVM.Storage.State.store EVM.Storage.State.touch

theorem writes : Writer.Checked code {start} {width} storageEffect storageBudget := by
  intro i e s xs m len
{cases}
  subst xs
  simp only [storageEffect,storageBudget]
{proof}

end {namespace}
"""
