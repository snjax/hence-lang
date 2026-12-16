"""Emit a nonpayable fixed-ABI constructor. Append one word per input before CREATE."""


def push(n: int, width=None) -> bytes:
    """Use PUSH0 for zero and optionally reserve an explicit operand width."""
    if type(n) is not int or not 0 <= n < 2**256:
        raise ValueError("expected an unsigned EVM word")
    if width is None:
        width = (n.bit_length()+7)//8
    if not 0 <= width <= 32 or n.bit_length() > 8*width:
        raise ValueError("value does not fit PUSH width")
    return bytes([0x5f+width]) + n.to_bytes(width, "big")


def _credit(credit, types, scalar_keys):
    if not isinstance(credit, (tuple, list)) or len(credit) != 3:
        raise ValueError("expected a constructor credit (base, kind, value)")
    base, kind, n = credit
    if type(base) is not int or not 0 <= base <= 2**160:
        raise ValueError("constructor credit base out of range")
    if any(key >= base for key in scalar_keys):
        raise ValueError("constructor credit must follow every scalar slot")
    if type(n) is not int or not (kind == "arg" and 0 <= n < len(types) or
                                  kind == "sender" and n == 0 or
                                  kind == "lit" and 0 <= n < 2**256):
        raise ValueError("invalid constructor credit source")
    return base, kind, n


def creation(runtime: bytes, types: list[str], bindings: list[tuple[int, str, int]],
             *, fields=(), credits=(), nonzero=(), distinct=(), deadline=None,
             allow_suffix=False, credit=None) -> bytes:
    """Bindings are (slot, arg|sender|lit|addr, index-or-literal).

    Fields are (bank tag, kind, value, owner argument). The owner index
    is None for the creator. A bank tag occupies one nonzero byte.
    Credits identify field indices with additive semantics. For each
    overlapping pair, accumulate the earlier source iff the owners match.
    Validate every address, including unused inputs, before the first SSTORE.
    Nonzero checks use argument indices. Distinct checks use pairs of
    argument indices or None for the creator, in evaluation order.
    Each pair rejects equal words. A deadline (slot, delay)
    stores the block timestamp plus delay only if that sum fits in a word.
    Fixed credit (base, source, n) initializes the caller's balance after
    the scalar slots. It cannot be combined with legacy bank writes.
    With allow_suffix, ignore bytes beyond the fixed ABI arguments. This
    mode belongs to Fixed scalar plans, not the legacy bank constructor.
    """
    if type(allow_suffix) is not bool or (allow_suffix and (fields or credits)):
        raise ValueError("expected a boolean suffix mode on a Fixed constructor")
    if any(ty not in ("uint", "address") for ty in types):
        raise ValueError("unsupported constructor input type")
    size = len(runtime)
    copied = size + 32*len(types)

    def load(index):
        if type(index) is not int or not 0 <= index < len(types):
            raise ValueError("constructor argument index out of range")
        return push(size+32*index, 2) + b"\x51"

    def operand(index):
        return b"\x33" if index is None else load(index)

    # PC 11 is the common empty REVERT handler.
    guards = b"".join(load(i) + bytes.fromhex("60a01c600b57")
                      for i, ty in enumerate(types) if ty == "address")
    guards += b"".join(load(i) + bytes.fromhex("15600b57") for i in nonzero)
    distinct = tuple(distinct)
    guards += b"".join(operand(i) + operand(j) + bytes.fromhex("14600b57") for i, j in distinct)
    stores = bytearray()
    seen = set()

    def store(slot):
        if slot in seen:
            raise ValueError("constructor assigns a slot twice")
        seen.add(slot)
        return push(slot) + b"\x55"

    if deadline is not None:
        slot, delay = deadline
        # Keep the sum on the stack and branch if timestamp > sum.
        stores += b"\x42\x80" + push(delay) + bytes.fromhex("01809111600b57") + store(slot)
    def source(kind, n):
        if kind == "arg":
            return load(n)
        if kind == "sender":
            return b"\x33"
        if kind in ("lit", "addr"):
            if kind == "addr" and n >= 2**160:
                raise ValueError("address literal out of range")
            return push(n)
        raise ValueError("unsupported constructor binding")

    tags = {}
    separated = {frozenset((a, b)) for a, b in distinct if a != b}
    credits = set(credits)
    if credit is not None and (fields or credits):
        raise ValueError("constructor credit is incompatible with bank fields and credits")
    for i, (tag, kind, n, owner) in enumerate(fields):
        if not 0 < tag < 256:
            raise ValueError("expected a nonzero constructor bank tag")
        previous = tags.setdefault(tag, [])
        who = operand(owner)
        contribution = source(kind, n)
        amount = contribution
        for j, prior, value in previous:
            if frozenset((owner, prior)) in separated:
                continue
            if i not in credits and j not in credits:
                raise ValueError("expected distinct owners for a shared constructor bank tag")
            amount += who + operand(prior) + b"\x14" + value + b"\x02\x01"
        # Keep the original contribution, never the cumulative amount.
        previous.append((i, owner, contribution))
        if owner is not None and types[owner] != "address":
            raise ValueError("expected address argument for field owner")
        stores += amount + push(tag, 1) + bytes.fromhex("60a01b") + who + b"\x01\x55"
    for slot, kind, n in bindings:
        stores += source(kind, n) + store(slot)
    if credit is not None:
        base, kind, n = _credit(credit, types, seen)
        stores += source(kind, n) + push(base) + b"\x33\x01\x55"

    offset = 24 + len(guards) + len(stores) + 5
    if offset + copied > 49152:
        raise ValueError("creation code and ABI arguments exceed EIP-3860 size limit")
    # CODESIZE < required (LT) or CODESIZE != required (XOR). Both
    # leave a nonzero error word to combine with CALLVALUE at the same PC.
    compare = b"\x10" if allow_suffix else b"\x18"
    head = push(offset + copied, 2) + b"\x38" + compare + bytes.fromhex("341715600f575b5f5ffd")
    # Copy only the runtime and declared argument words, never the suffix.
    loader = b"\x5b" + push(copied, 2) + push(offset, 2) + b"\x5f\x39"
    init = head + loader + guards + stores + push(size, 2) + b"\x5f\xf3"
    assert len(init) == offset
    return init + runtime


def plan_decl(types, bindings, *, nonzero=(), distinct=(), deadline=None, allow_suffix=False, credit=None):
    """Print proposed IR, with no proof steps or certified facts."""
    def source(kind, n):
        return ".caller" if kind == "sender" else f".{'arg' if kind == 'arg' else 'lit'} {n}"

    slot, delay = deadline or (0, 0)
    mode = "" if deadline is not None else "  timed := false\n"
    if allow_suffix:
        mode += "  allowSuffix := true\n"
    if credit is not None:
        bindings = tuple(bindings)
        keys = [key for key, _, _ in bindings]
        if deadline is not None:
            keys.append(slot)
        base, kind, n = _credit(credit, types, keys)
        mode += f"  credit := some ({base}, {source(kind, n)})\n"
    inputs = ", ".join("." + ty for ty in types)
    pairs = ", ".join(f"({i}, {j})" for i, j in distinct)
    guard = f"  distinct := [{pairs}]\n" if pairs else ""
    writes = ", ".join(f"⟨{key}, {source(kind, n)}⟩" for key, kind, n in bindings)
    return f"""def creationPlan : IR.Auto.Batch.Timed.Plan where
  types := [{inputs}]
  nonzero := {list(nonzero)}
{guard}  slot := {slot}
  delay := {delay}
{mode}  writes := [{writes}]"""


def lean_plan(namespace, types, bindings, **options):
    return f"""-- Generated from the DSL constructor. Checked against both source and bytecode.
import FormalEVM.IR.Auto.Batch.Timed

namespace {namespace}

{plan_decl(types, bindings, **options)}

end {namespace}
"""
