"""Compile a finite Auto migration plan and replay its exact runtime in Lean.

This is unguarded frame code. Authorization, one-time invocation and the
implementation switch belong to the surrounding upgrade protocol.
"""
from auto_ast import formula
from auto_recode import materialized, occupied, rows
from inventory_boot import push
from segments import boundaries


def materialize(image, tree):
    """Compile a checked Nat decoder, with the left operand on top of the stack."""
    def visit(t):
        op, x, *rest = t
        if op == "lit":
            return push(x)
        if op == "scalar":
            if x in image.wide:
                raise ValueError("migration formula requires a one-word input")
            return read(image, x)
        opcode = {"add": 1, "mul": 2, "sub": 3, "div": 4}[op]
        return visit(rest[0]) + visit(x) + bytes([opcode])

    # Reject missing or cyclic references before read() can default to zero.
    return visit(formula(tree, set(image.slots) | {p.high for p in image.packing}))


def read(image, key):
    """Low limb for a wide scalar, decoded lane for a packed one."""
    for pair in image.packing:
        if key == pair.high:
            lane = push(image.slots[pair.low]) + b"\x54" + push(pair.bits) + b"\x1c"
            return lane + (push(pair.bias) + b"\x01" if pair.bias else b"")
        if key == pair.low:
            return push(image.slots[key]) + b"\x54" + push(pair.radix - 1) + b"\x16"
    if key in image.slots:
        return push(image.slots[key]) + b"\x54"
    if key in image.derived:
        return materialize(image, image.derived[key])
    return push(0)


def emit(image, expr):
    match expr:
        case ("clear",):
            return push(0)
        case ("word" | "low", name):
            return read(image, name)
        case ("high", name):
            return push(image.wide[name]) + b"\x54" if name in image.wide else push(0)
        case ("packed", x, y, bits, bias):
            upper = push(bias) + read(image, y) + b"\x03" if bias else read(image, y)
            return upper + push(bits) + b"\x1b" + read(image, x) + b"\x01"
    raise ValueError("unknown migration encoding")


def runtime(a, b, *, proxy=None):
    plan = rows(a, b)
    # A bank-only upgrade can preserve every address in place. The proxy
    # still commits its one-shot version update as a real storage write.
    if not plan and proxy is None:
        raise ValueError("migration code requires at least one scalar write")
    # Save all values on the stack before any write, including cyclic moves.
    values = b"".join(emit(a, expr) for _, expr in plan)
    stores = b"".join(push(i) + b"\x55" for i, _ in reversed(plan))
    return values + stores + b"\x00"


def trace(code, *, proxy=None, bound_image=False, layout=None):
    """Emit a proof of the actual opcodes. Lean checks the PCs, stack limits,
    the gas bound, receipt and each word against the independently bound plan.
    """
    if layout is not None and proxy is None:
        raise ValueError("bounded relay requires a migration proxy")
    if proxy is not None:
        from auto_proxy import local
        code = local(proxy, code, bound_image=bound_image, layout=layout)
    pcs = list(boundaries(code))
    if (not code or len(code) > 24576 or pcs[-1] != len(code) or code[pcs[-2]] != 0):
        raise ValueError("expected a complete migration runtime ending in STOP")
    steps, gas, reads, writes = [], 0, 0, 0
    def first_write(prev):
        if not writes:
            steps.extend(["  cases ro : e.static", f"  case true => exact {prev}.staticWrite rfl ro",
                          "  case false =>"])

    for i, pc in enumerate(pcs[:-2]):
        op, prev = code[pc], f"h{i}"
        if op == 0x54 and not writes:
            term = f"{prev}.load rfl (of_decide_eq_true rfl)"
            gas += 2100
            reads += 1
        elif op == 0x55:
            first_write(prev)
            term = f"{prev}.store rfl ro (of_decide_eq_true rfl)"
            gas += 22100
            writes += 1
        elif op in (0x16, 0x1b, 0x1c) and not writes:
            if op == 0x16:
                if not i or not 0x60 <= code[pcs[i-1]] <= 0x7f:
                    raise ValueError("no literal lane mask in migration")
                mask = int.from_bytes(code[pcs[i-1]+1:pc], "big")
                term = f"tickMask {mask.bit_length()} {prev} rfl"
            elif op == 0x1b:
                term = f"tickLeft {prev} rfl (of_decide_eq_true rfl)"
            else:
                term = f"tickRight {prev} rfl"
            term += " (of_decide_eq_true rfl)"
            gas += 3
        else:
            if 0x60 <= op <= 0x7f:
                value = int.from_bytes(code[pc+1:pcs[i+1]], "big")
                step = (f"Storage.step_next (Checked.pushWide (n := {op-95}) (x := {value}) "
                        "(by decide) rfl rfl)")
            elif op == 0x5f or (op in (0x01, 0x02, 0x03, 0x04) and not writes):
                step = f"Region.op{op:02x} rfl"
            else:
                raise ValueError(f"unexpected migration opcode 0x{op:02x} at pc {pc}")
            term = f"instruction {prev} _ _ ({step}) (of_decide_eq_true rfl)"
            gas += {0x5f: 2, 0x02: 5, 0x04: 5}.get(op, 3)
        steps.append(("    " if writes else "  ") + f"have h{i+1} := {term}")
    if not writes and proxy is None:
        raise ValueError("migration code has no SSTORE")
    # Bind each touch explicitly. Definitional normalization of a nested
    # warmed storage record scales poorly as the number of reads grows.
    last = f"h{len(pcs)-2}"
    if proxy is not None:
        # The authorization block loads the version once. The final
        # SSTORE, including the stipend check, is part of the same path.
        reads += 1
        gas += 2190 + 3 + 2 + 3 + 22100
        indent = "    " if writes else "  "
        steps += [
            f"{indent}have v := instruction {last} _ _ (Storage.step_next (Proof.Steps.push1 "
            "(a := 1) rfl rfl)) (of_decide_eq_true rfl)",
            f"{indent}have z := instruction v _ _ (Region.op5f rfl) (of_decide_eq_true rfl)",
            f"{indent}have k := instruction z _ _ (Region.op19 rfl) (of_decide_eq_true rfl)",
        ]
        first_write("k")
        steps.append("    have switched := k.store rfl ro (of_decide_eq_true rfl)")
        last = "switched"
    touched = ".touch (" * reads + "⟨rfl,rfl⟩" + ")" * reads
    stores = ".store (" * writes + touched + ") ?_" * writes
    steps += [f"    have done := {last}.halt (bound := {gas}) (rev := false) (data := []) rfl (by decide)",
              "    refine ⟨_, done, ?_⟩", "    unfold migration", f"    refine {stores}"]
    return gas, "\n".join(steps)


def proof(a, b, code, tactics, *, proxy=None, layout=None):
    cap, steps = trace(code, proxy=proxy, bound_image=True, layout=layout)
    if proxy is None:
        start = f"""theorem executes : Migration.Executes migration Earlier.layout migrationCode {cap} := by
  intro s valid safety i e
  have h0 : Reached migrationCode i e s 0 {{}} s := Reached.start (Storage.Path.refl _ _) .refl"""
    elif layout is not None:
        # The actual code fixes the PC of the first migration instruction.
        # Source and ABI linkage remain separate from this opcode trace.
        admin, first, second = proxy
        start = f"""def relay : Proof.Account.Proxy.Config := ⟨{admin}, {first}, {second}, true⟩
def bounds : ProxyWidths.Table := ⟨.{layout.mode}, {list(layout.cells)}⟩

theorem relayChecked : BoundedRelay.check relay bounds false migrationCode = true := by
  {tactics.closed}

theorem adminChecked : Migration.Admin.check relay (some bounds) migrationCode = true := by
  {tactics.closed}

theorem executes : Migration.ActivatesAt migration Earlier.layout relay migrationCode {cap} := by
  intro s valid safety i e hit permit
  have h0 := Migration.Admin.allowed (i := i) adminChecked e s hit
  rw [ite_eq_left permit] at h0"""
    else:
        from auto_proxy import ENTRY
        admin, first, second = proxy
        start = f"""def relay : Proof.Account.Proxy.Recode.Image :=
  ⟨⟨{admin}, {first}, {second}, true⟩, {list(code[ENTRY:])}⟩

theorem executes : Migration.Activates migration Earlier.layout relay {cap} := by
  intro s valid safety i e hit permit
  have h0 := Proof.Account.Proxy.Recode.allowed relay i e s hit
  rw [ite_eq_left permit] at h0"""
    hints = "\n".join(f"  have bound{k} := valid {k} (by decide)\n"
                      f"  simp only [modulus,Nat.reducePow] at bound{k}" for k in sorted(occupied(a)))
    # Lowering a biased lane can commute the summands inside a denominator.
    # Preserve existing certificates when no physical field is being added.
    normalize = ("      try simp (disch := omega) only [Nat.mod_eq_of_lt, Nat.add_comm]\n"
                 if materialized(a, b) else "")
    # Normalize warmth first. Authorization and previous reads both wrap SLOAD operands.
    # Normalize checked SUB before rewriting EVM words as large Nat literals.
    # Otherwise Presburger arithmetic sees a quotient of a huge modular term.
    return f"""
open EVM IR

def migrationCode : Bytes := {list(code)}

{start}
{hints}
  simp [migration,Migration.Encoding.Safe,Migration.Encoding.eval,state,Earlier.layout,List.lookup,modulus] at safety
{steps}
    all_goals
      try simp only [Storage.State.touch]
      repeat' rw [subWord (by unfold modulus at *; omega) (by unfold modulus; omega)]
      simp [Migration.Encoding.eval,state,Earlier.layout,List.lookup,modulus,Storage.State.touch]
{normalize}    all_goals first | (rw [Nat.mod_eq_of_lt (by omega)]; omega) | {tactics.arithmetic}
"""
