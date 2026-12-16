"""Propose Cancun deployment caps for argument-free Auto packages.

Verified.creationGas checks the number against Genesis.cap and the deployment
proof. The access-list charge is additional, including duplicate entries.
"""

from gas_meter import intrinsic
from inventory_boot import push


def _literal(code: bytes, pc: int) -> tuple[int, int]:
    if pc >= len(code) or not 0x5f <= code[pc] <= 0x7f:
        raise ValueError("expected a constructor literal")
    end = pc + 1 + code[pc] - 0x5f
    n = int.from_bytes(code[pc+1:end], "big")
    if code[pc:end] != push(n):
        raise ValueError("expected a complete minimal constructor literal")
    return n, end


def _writes(body: bytes) -> int:
    """Read the physical store sequence. PUSH data may contain opcodes."""
    pc = gas = 0
    endowed = bytes.fromhex("60 a0 1b 33 01 55")
    while pc < len(body):
        caller = body[pc] == 0x33
        if caller:
            pc += 1
        else:
            value, pc = _literal(body, pc)
            if not value:
                raise ValueError("zero initializers must be omitted")
        key, pc = _literal(body, pc)
        if body.startswith(b"\x55", pc):
            gas += (2 if caller else 3) + (3 if key else 2) + 22100
            pc += 1
        elif not caller and 0 < key < 256 and body.startswith(endowed, pc):
            gas += 3 + 14 + 22100
            pc += len(endowed)
        else:
            raise ValueError("unsupported Auto constructor store")
    return gas


def limit(init: bytes, runtime: bytes) -> int:
    """Total for a zero-value creation, before Deployment.accessFee."""
    n = len(runtime)
    offset = len(init) - n
    if (len(init) > 49152 or n > 24576 or runtime[:1] == b"\xef"
            or offset <= 0 or not init.endswith(runtime)):
        raise ValueError("invalid Auto deployment images")
    prefix = init[:offset]
    legacy = bytes.fromhex("34 15 60 08 57 5f 5f fd 5b")
    if prefix.startswith(legacy):
        pc, guard = len(legacy), 19
    else:
        dst, end = _literal(prefix, 1)
        if (prefix[0] != 0x34 or prefix[end:end+1] != b"\x57" or dst < offset
                or not init.startswith(bytes.fromhex("5b 5f 5f fd"), dst)):
            raise ValueError("expected a shared constructor reject arm")
        pc, guard = end + 1, 15
    trailer = push(n) + b"\x80" + push(offset) + bytes.fromhex("5f 39 5f f3")
    if not prefix[pc:].endswith(trailer):
        raise ValueError("expected the Auto runtime copy and return")
    stores = _writes(prefix[pc:-len(trailer)])
    words = (n + 31) // 32
    copy_return = (16 if n else 15) + 6 * words + words * words // 512
    base = intrinsic(init) + 32000 + 2 * ((len(init) + 31) // 32)
    return base + guard + stores + copy_return + 200 * n
