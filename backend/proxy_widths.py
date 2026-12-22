"""Propose one PUSH32 calldata width table for two parsed Auto exports.

Recheck against both source contracts with IR.Auto.ProxyWidths.Table.check.
Only closed interfaces are supported. A miss may lose trailing bytes.
"""
from . import bucket

UPGRADE = 0xD55EC697  # upgrade()


def _rows(parsed):
    functions = [item["type"] for item in parsed["abi"]]
    if set(functions) - {"constructor", "function", "event", "error"}:
        raise ValueError("proxy widths require a closed ABI without receive or fallback")
    methods = parsed["ast"]["contract"]["methods"]
    if functions.count("function") != len(methods):
        raise ValueError("inconsistent proxy ABI")
    for tag, method in zip(parsed["selectors"], methods, strict=True):
        if type(tag) is not int or not 0 <= tag < 2**32 or tag == UPGRADE:
            raise ValueError("invalid selector or collision with upgrade()")
        # Use wire words, since a single static tuple can occupy two slots.
        words = method["inputs"]
        rest = iter(words)
        for ty in rest:
            if ty == "uintHi" and next(rest, None) == "uintLo":
                continue
            if ty not in {"uint", "uint8", "address", "bool"}:
                raise ValueError("expected static ABI input words")
        width = 4 + 32 * len(words)
        if width >= 256:
            raise ValueError("proxy width does not fit in one byte")
        yield tag, width


def synthesize(first, second) -> tuple[str, bytes]:
    """Share cells for equal widths only. Never round a request up to fit."""
    rows = [*_rows(first), *_rows(second)]
    for mode in ("high", "low"):
        cells = [0] * 32
        for tag, width in rows:
            index = bucket.index(mode, tag)
            if cells[index] not in (0, width):
                break
            cells[index] = width
        else:
            return mode, bytes(width or 4 for width in cells)
    raise ValueError("conflicting calldata widths in both high and low tables")


def length_block(mode: str, cells: bytes) -> bytes:
    """Push min(CALLDATASIZE, table[selector]) on an open stack.

    Reserve four stack slots. The block has no embedded destinations, memory
    accesses or branches. Check the bytes with IR.Auto.ProxyWidths.Block.check
    and the proposal separately with Table.check against both implementations.
    """
    if type(cells) is not bytes or len(cells) != 32 or min(cells) < 4:
        raise ValueError("expected 32 widths preserving the selector")
    if mode == "high":
        index = bytes.fromhex("60fb1c")        # SHR 251
    elif mode == "low":
        index = bytes.fromhex("60e01c601f16")  # SHR 224, AND 31
    else:
        raise ValueError("unsupported proxy width index")
    # Flip the differing bits of the width only for a shorter input.
    return (b"\x7f" + cells + bytes.fromhex("5f35") + index +
            bytes.fromhex("1a8036108136180218"))
