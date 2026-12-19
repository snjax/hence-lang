"""Generate shared Lean evidence for EVM instructions on symbolic stacks."""
from auto_spec import seq
from segments import SHAPES, boundaries


IMPORT = "import Hence.IR.Auto.Instruction"


class Replay:
    """Only names of facts proved in this certificate, never previous results."""

    def __init__(self, contract):
        self.errors = {}
        self.destinations = False
        self.trivial = not (contract["invariants"] or contract["addresses"] or contract["events"])

    def error(self, proofs, pc, decl, arity, closed):
        key = pc, decl, arity
        if key not in self.errors:
            name = f"encoder{len(self.errors)}"
            proofs.append(f"theorem {name} : errorBlock code {pc} (errorTag {decl}) {arity} = true := by {closed}")
            self.errors[key] = name
        return self.errors[key]

    def destination(self, proofs, code, closed):
        if not self.destinations:
            # PUSH payloads can contain 0x5b. Check our entire proposal
            # against the canonical scan before using it on a branch.
            pcs = [pc for pc in boundaries(code) if pc < len(code) and code[pc] == 0x5b]
            proofs.append(f"theorem destinations : jumpdests code = {seq(reversed(pcs))} := by {closed}")
            self.destinations = True
        return "(by rw [destinations]; decide +kernel)"


def step(image, pc, path, gas, end, stack):
    """Lean infers gas and checks the PC and stack with the opcode lemma. For
    JUMP and folded constant operations keep the explicit successor."""
    op = image.runtime[pc]
    rule = None
    if image.replay:
        if op in SHAPES and op not in (0x19, 0x1c):
            rule = f"Region.op{op:02x} (by rfl)"
        elif op in (0x60, 0x61):
            push, key = ("Proof.Steps.push1", "a") if op == 0x60 else ("Region.push2", "value")
            n = int.from_bytes(image.runtime[pc+1:end], "big")
            rule = f"Storage.step_next ({push} ({key} := {n}) (by rfl) (by rfl))"
        # For PUSH3..PUSH32 use tick below. Region.Steps has no width-specific
        # lemmas for these opcodes. Lean reduces the read from the actual code.
    if rule is not None:
        return f"instruction {path} {end} {seq(stack)} ({rule}) (of_decide_eq_true rfl)"
    return f"tick {path} {gas} {end} {seq(stack)} (by rfl) (by simp)"
