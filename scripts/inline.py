"""Candidate stack fragment and relocation proof for a two-word arithmetic body."""


def decode(data):
    """Parse at instruction boundaries. Never match bytes inside PUSH data."""
    pc = 0
    while pc < len(data):
        start = pc
        op = data[pc]
        pc += 1 + max(0, min(32, op-0x5f)) * (op <= 0x7f)
        if pc > len(data):
            raise ValueError("Truncated PUSH")
        if op == 0x60 and pc < len(data) and data[pc] == 0x35:
            pc += 1
            yield {4: "a", 36: "b"}[data[start+1]]
        else:
            yield data[start:pc]


def binary(op, x, y):
    return {1: f"(({x}+{y})%modulus)", 2: f"(({x}*{y})%modulus)",
            3: f"(({x}+modulus-{y})%modulus)", 4: f"({x}/{y})",
            6: f"(if {y} = 0 then 0 else {x}%{y})", 16: f"(flag ({x} < {y}))",
            17: f"(flag ({x} > {y}))", 22: f"({x} &&& {y})", 23: f"({x} ||| {y})",
            24: f"({x} ^^^ {y})", 28: f"({y} >>> {x})"}[op]


def render(name, body, plain, hint, *, tight=False, deferred=None):
    ops = list(decode(body))
    code, lines, stack = bytearray(), [], ["a", "b"]
    paid, peak = 0, 2

    def emit(data):
        nonlocal paid, peak
        op = data[0]
        start = len(code)
        code.extend(data)
        fee = {2: 5, 4: 5, 6: 5, 0x50: 2, 0x5f: 2}.get(op, 3)
        if 0x5f <= op <= 0x7f:
            stack.insert(0, str(int.from_bytes(data[1:], "big")))
        elif 0x80 <= op <= 0x8f:
            stack.insert(0, stack[op-0x80])
        elif 0x90 <= op <= 0x9f:
            n = op-0x8f
            stack[0], stack[n] = stack[n], stack[0]
        elif op == 0x50:
            stack.pop(0)
        elif op == 0x15:
            stack[0] = f"(flag ({stack[0]} = 0))"
        else:
            stack.insert(0, binary(op, stack.pop(0), stack.pop(0)))
        peak = max(peak, len(stack))
        paid += fee
        values = "::".join(stack + ["stk"])
        lines.append(f"""    refine Inline.tick (k := {start}) (toPC := {len(code)}) (fee := {fee}) (next := {values})
      (by exact ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl⟩) (by rfl)
      (by simp only [List.length_cons]; omega) ?_""")

    # A total fragment can omit the failure flag. The stack already holds
    # both words in the order required by these shorter arithmetic blocks.
    single = tight and plain
    commute = ""
    # Consume the input words immediately when their only uses are the first two loads.
    if ops[:2] in (["a", "b"], ["b", "a"]) and not any(isinstance(v, str) for v in ops[2:]):
        direct = ops[0] == "a"
        ops = ops[2:]
        remaining = b"".join(ops)
        if direct and single and remaining == bytes.fromhex("818116911860011c01"):
            commute = ", Nat.and_comm b a, Nat.xor_comm a b"
        elif direct and tight and not plain and remaining == bytes.fromhex("8101809111"):
            ops = list(decode(bytes.fromhex("8101908110")))
            hint = hint.replace(".checkedAdd ", ".checkedAddRight ")
        elif direct:
            emit(b"\x90")
    for v in ops:
        if isinstance(v, str):
            pos = stack.index(v)
            if pos >= 16:
                raise ValueError("Inline input deeper than DUP16")
            emit(bytes([0x80 + pos]))
        else:
            emit(v)
    if plain and not single:
        emit(b"\x5f")
    if deferred:
        # Keep [overflow, word, invalid] while removing scratch values.
        # SWAP3 POP rotates the top three words left once.
        scratch = len(stack) - 3
        for _ in range(scratch):
            emit(b"\x92")
            emit(b"\x50")
        turns = (2 - scratch) % 3
        for pos in ({0: (), 1: (2, 1), 2: (1, 2)})[turns]:
            emit(bytes([0x8f + pos]))
    else:
        scratch = len(stack) - (1 if single else 2)
        for _ in range(scratch):
            emit(b"\x90" if single else b"\x91")
            emit(b"\x50")
        if not single and scratch % 2:
            emit(b"\x90")
    witness = ", ".join(stack)
    spec = "InlinePlain" if single else "Inline"
    proof, extra, tail, open_more = "Correct method.result (x i) (y i) _ _", "", "", ""
    if deferred is not None:
        spec = "InlineLast " + str(deferred).lower()
        open_more = " Proof.Cell.Deferred"
        witness = witness if deferred else "0, " + witness
        proof = "Residue (x i) (y i) method.result _ _ _"
        extra = "by simp, "
        tail = "\n    simp only [flags, Bool.false_eq_true, ite_false, ite_true]"
    return bytes(code), paid, peak, f"""
namespace FormalEVM.Certificates.{name}
open EVM Proof{open_more}
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def fragment : Bytes := {list(code)}

theorem inlined : {spec} method fragment {paid} {peak} where
  fits := by decide
  execute := by
    intro a b wa wb p q mem request stk room
    refine ⟨{witness}, ?_, {extra}?_⟩
    · let i := Inline.args a b
      have op : {proof} := {hint}
      simpa only [i, Inline.first wa, Inline.second wb, Nat.zero_or, Nat.or_zero{commute}] using op{tail}
{chr(10).join(lines)}
    exact .refl _

end FormalEVM.Certificates.{name}
"""
