"""Recover guard blocks from linked bytes and check each branch against the DSL."""
import json
from textwrap import indent

from market_reserve import PATHS

MODULE = "FormalEVM.IR.Auto.ServiceInteraction"


def claim(labels, *, execution=False):
    kind = "Execution" if execution else "Certificate"
    return (f"IR.Auto.ServiceTrades.{kind} raw DSL.Exchange.Full.imports code plan targets "
            f"{labels['receive']} gates trades {labels['query']} locks")


def block(code, pc, ops, end=None):
    """The entry block ends in JUMP. The next falls through to a lock."""
    names = {byte: name for name, (byte, _) in ops.items()}
    result = []
    while end is None or pc < end:
        if pc >= len(code):
            raise ValueError("unterminated guard block")
        byte = code[pc]
        pc += 1
        if 0x60 <= byte <= 0x63:
            width = byte - 0x5f
            result.append((width, int.from_bytes(code[pc:pc+width], "big")))
            pc += width
        elif byte in names:
            result.append(names[byte])
            if byte == 0x56 and end is None:
                return result
        else:
            raise ValueError(f"unsupported guard opcode {byte:#x} at {pc-1}")
    if not result or pc != end:
        raise ValueError("invalid guard boundary")
    return result


def bounds(row):
    return "[" + ",".join(
        "⟨" + ",".join(map(json.dumps, (g["slot"] == 2, g["bound"] == "min",
                                        g["strict"], g["argument"]))) + "⟩"
        for g in row["limits"]) + "]"


def guards(rows):
    return "[" + ", ".join(".value" if op == "value" else f".{op} {i}" for op, i in rows) + "]"


def guarded_steps(key, blocks, entry_steps):
    """Symbolically replay each actual block. Discharge a failed branch
    against the source conditions, then use *all* successful checks at exit.
    """
    checks, body, accepted = [], [], []
    simplify = "simp [Proof.flag_zero, Nat.or_eq_zero_iff, narrow, -Nat.reducePow, gt_iff_lt]"
    guard = f"{simplify} at needed ⊢ <;> omega"
    for i, (pc, parts) in enumerate(blocks):
        _, predicate, steps = entry_steps(pc, parts, guard=guard)
        checks.append(f"theorem {key}_block{i} : {predicate} := by native_decide")
        body.extend([f"  have facts := {key}_block{i}", steps])
        accepted.extend(f"ok{pc}_{j}" for j, op in enumerate(parts) if op == "branch")
    at = f"at {' '.join(accepted)} ⊢" if accepted else ""
    if accepted:
        body.extend(["  refine CheckedPath.done ?_", f"  {simplify} {at} <;> omega"])
    else:
        body.append("  exact CheckedPath.done True.intro")
    return "\n".join(checks), "\n".join(body)


def positive_amount(route, reader=None):
    """Solve the price kernel's domain from the declared guards alone."""
    if reader is None:
        intro = "intro d valid"
        facts = "Route.valid, IR.Auto.ServicePriceInputs.amount, IR.Auto.ServicePriceInputs.fromValue"
    else:
        intro = "intro d peer side early late"
        facts = f"{reader}, Decoder.extra, passesAt"
    return f"""{intro}
simp [{route}, {facts}, passes, Guard.holds, IR.Auto.ServiceReplay.arg] at * <;> omega"""


def checked_path(key, start, shared, acquire, code, ops, entry_steps):
    checks, body = guarded_steps(key, [(start, block(code, start, ops)),
                                       (shared, block(code, shared, ops, acquire))], entry_steps)
    if key == "receiveGuard":
        head = f"""theorem {key}_checked : Receiving code {start} {acquire} reject := by
  intro d tag"""
    else:
        head = f"""theorem {key}_checked : Checked {key} code reject := by
  intro d
  simp only [{key}, Route.valid, Route.stack, Route.index, passes, Guard.holds, IR.Auto.ServiceReplay.arg]"""
    return f"{checks}\n{head}\n{body}\n"


def generate(plan, code, labels, ops, entry_steps):
    proof = ["""section
open IR.Auto.ServiceTrades IR.Auto.ServiceReplay World.Execution
attribute [local irreducible] CheckedPath
set_option linter.unusedSimpArgs false"""]
    names = []
    for row in plan["direct"]:
        key = f"trade{len(names)}"
        names.append(key)
        name, path = row["name"], row["path"]
        direction, exact, lock = PATHS[path]
        ether = direction == "ethToToken"
        transfer = row["recipient"] is not None
        start, acquire = labels[name + ".body"], labels[lock]
        proof.append(f"""def {key} : Route := ⟨{json.dumps(name)}, {str(ether).lower()},
    .{exact}, {str(transfer).lower()}, {guards(row["guards"])}, {start}, {acquire}, {str(row["strict"]).lower()}⟩""")
        proof.append(checked_path(key, start, labels[path], acquire, code, ops, entry_steps))
    proof.append(checked_path("receiveGuard", labels["receive"], labels["ethCheck"],
                              labels["acquireEI"], code, ops, entry_steps))
    cases = " | ".join(["rfl"] * len(names))
    paths = "\n".join(f"    · exact {key}_checked" for key in names)
    domains = "\n".join(indent("· " + positive_amount(key).replace("\n", "\n  "), "    ") for key in names)
    proof.append(f"""def trades := [{', '.join(names)}]
theorem direct : {claim(labels)} where
  admitted := admission
  parsed := by native_decide
  reserves := reserves
  connected := by native_decide
  receive := receiveGuard_checked
  positive := by
    intro r h
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with {cases}
{domains}
  paths := by
    intro r h
    simp only [trades, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with {cases}
{paths}
end
""")
    return "\n".join(proof)
