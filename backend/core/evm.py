"""Opcodes, keccak256, a label assembler and a disassembler. No dependencies."""
from functools import lru_cache

WORD = 1 << 256
MAX = WORD - 1

# name: (byte, stack inputs, stack outputs, static gas)
OPS = {
    "stop": (0x00, 0, 0, 0), "add": (0x01, 2, 1, 3), "mul": (0x02, 2, 1, 5), "sub": (0x03, 2, 1, 3),
    "div": (0x04, 2, 1, 5), "mod": (0x06, 2, 1, 5), "addmod": (0x08, 3, 1, 8), "mulmod": (0x09, 3, 1, 8),
    "lt": (0x10, 2, 1, 3), "gt": (0x11, 2, 1, 3), "slt": (0x12, 2, 1, 3), "sgt": (0x13, 2, 1, 3),
    "eq": (0x14, 2, 1, 3), "iszero": (0x15, 1, 1, 3), "and": (0x16, 2, 1, 3), "or": (0x17, 2, 1, 3),
    "xor": (0x18, 2, 1, 3), "not": (0x19, 1, 1, 3), "byte": (0x1a, 2, 1, 3),
    "shl": (0x1b, 2, 1, 3), "shr": (0x1c, 2, 1, 3), "keccak": (0x20, 2, 1, 30),
    "self": (0x30, 0, 1, 2), "balance": (0x31, 1, 1, 2600), "caller": (0x33, 0, 1, 2),
    "callvalue": (0x34, 0, 1, 2), "calldataload": (0x35, 1, 1, 3), "calldatasize": (0x36, 0, 1, 2),
    "calldatacopy": (0x37, 3, 0, 3), "codesize": (0x38, 0, 1, 2), "codecopy": (0x39, 3, 0, 3),
    "extcodesize": (0x3b, 1, 1, 2600), "returndatasize": (0x3d, 0, 1, 2),
    "returndatacopy": (0x3e, 3, 0, 3), "timestamp": (0x42, 0, 1, 2), "selfbalance": (0x47, 0, 1, 5),
    "pop": (0x50, 1, 0, 2), "mload": (0x51, 1, 1, 3), "mstore": (0x52, 2, 0, 3),
    "sload": (0x54, 1, 1, 2100), "sstore": (0x55, 2, 0, 22100), "jump": (0x56, 1, 0, 8),
    "jumpi": (0x57, 2, 0, 10), "gas": (0x5a, 0, 1, 2), "jumpdest": (0x5b, 0, 0, 1),
    "tload": (0x5c, 1, 1, 100), "tstore": (0x5d, 2, 0, 100), "mcopy": (0x5e, 3, 0, 3),
    "log0": (0xa0, 2, 0, 375), "log1": (0xa1, 3, 0, 750), "log2": (0xa2, 4, 0, 1125),
    "log3": (0xa3, 5, 0, 1500), "log4": (0xa4, 6, 0, 1875),
    "create": (0xf0, 3, 1, 32000), "call": (0xf1, 7, 1, 2600), "return": (0xf3, 2, 0, 0),
    "staticcall": (0xfa, 6, 1, 2600), "revert": (0xfd, 2, 0, 0),
}
NAMES = {v[0]: k for k, v in OPS.items()}
NAMES |= {0x5f: "push0"} | {0x5f+i: f"push{i}" for i in range(1, 33)}
NAMES |= {0x7f+i: f"dup{i}" for i in range(1, 17)} | {0x8f+i: f"swap{i}" for i in range(1, 17)}

_RC, _ROT = [], [[0]*5 for _ in range(5)]


def _tables():
    r = 1
    for _ in range(24):
        c = 0
        for j in range(7):
            r = (r << 1) ^ ((r >> 7) * 0x171)
            if r & 2:
                c ^= 1 << ((1 << j) - 1)
        _RC.append(c)
    x, y = 1, 0
    for t in range(24):
        _ROT[x][y] = (t+1)*(t+2)//2 % 64
        x, y = y, (2*x+3*y) % 5


_tables()


@lru_cache(maxsize=1 << 16)
def keccak(data: bytes) -> bytes:
    m64 = (1 << 64) - 1
    rol = lambda v, n: ((v << n) | (v >> (64-n))) & m64 if n else v
    pad = bytearray(data) + b"\x01" + bytes(-(len(data)+1) % 136)
    pad[-1] |= 0x80
    a = [[0]*5 for _ in range(5)]
    for block in range(0, len(pad), 136):
        for i in range(17):
            a[i % 5][i//5] ^= int.from_bytes(pad[block+8*i:block+8*i+8], "little")
        for rc in _RC:
            c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
            d = [c[x-1] ^ rol(c[(x+1) % 5], 1) for x in range(5)]
            b = [[0]*5 for _ in range(5)]
            for x in range(5):
                for y in range(5):
                    b[y][(2*x+3*y) % 5] = rol(a[x][y] ^ d[x], _ROT[x][y])
            a = [[b[x][y] ^ (~b[(x+1) % 5][y] & b[(x+2) % 5][y]) for y in range(5)] for x in range(5)]
            a[0][0] ^= rc
    return b"".join(a[i % 5][i//5].to_bytes(8, "little") for i in range(4))


def hash_words(*words):
    return int.from_bytes(keccak(b"".join(w.to_bytes(32, "big") for w in words)), "big")


def selector(signature):
    return int.from_bytes(keccak(signature.encode())[:4], "big")


def topic(signature):
    return int.from_bytes(keccak(signature.encode()), "big")


def push(n):
    size = (n.bit_length()+7)//8
    if not 0 <= n < WORD:
        raise ValueError(f"not a word: {n}")
    return bytes([0x5f+size]) + n.to_bytes(size, "big")


@lru_cache(maxsize=None)
def constant(n, byte_weight=1.0, sparse=False):
    """Cheapest known code for a literal, as (bytes, gas)."""
    best = push(n), 2 if n == 0 else 3
    price = lambda c: c[1] + byte_weight*len(c[0])
    options = []
    if n.bit_length() > 24:
        low = (n & -n).bit_length() - 1
        if low >= 8:
            code, gas = constant(n >> low, byte_weight)
            options.append((code + push(low) + b"\x1b", gas+6))
        ones = MAX ^ n
        if ones.bit_length() < n.bit_length():
            code, gas = constant(ones, byte_weight)
            options.append((code + b"\x19", gas+3))
        if (n+1).bit_count() == 1 and n != MAX:   # a mask of low ones
            options.append((b"\x5f\x19" + push(256-n.bit_length()) + b"\x1c", 11))
    if sparse and n.bit_length() > 64:
        # Split at a run of zero bits. Both halves are exact, with no carry or truncation.
        for end in range(8, n.bit_length()-32, 8):
            tail = n % (1 << end)
            rest = n - tail
            shift = (rest & -rest).bit_length() - 1
            if not tail or shift - end < 32:
                continue
            high = rest >> shift
            code = push(tail) + (b"\x80" if tail == high else push(high))
            options.append((code + push(shift) + b"\x1b\x17", 15))
    return min([best, *options], key=price)


def assemble(items):
    """Items are bytes, ("label", x), ("ref", x[, add]) or ("data", x) for a label
    that is not a jump target. References use the shortest PUSH at a fixed point."""
    width = {i: 1 for i, it in enumerate(items) if it[0] == "ref"}
    while True:
        pc, labels = 0, {}
        for i, it in enumerate(items):
            if isinstance(it, bytes):
                pc += len(it)
            elif it[0] == "label":
                labels[it[1]] = pc
                pc += 1
            elif it[0] == "data":
                labels[it[1]] = pc
            else:
                pc += 1 + width[i]
        grew = False
        for i in width:
            value = labels[items[i][1]] + (items[i][2] if len(items[i]) > 2 else 0)
            need = max(1, (value.bit_length()+7)//8)
            if need > width[i]:
                width[i], grew = need, True
        if not grew:
            break
    out = bytearray()
    for i, it in enumerate(items):
        if isinstance(it, bytes):
            out += it
        elif it[0] == "label":
            out.append(0x5b)
        elif it[0] == "ref":
            value = labels[it[1]] + (it[2] if len(it) > 2 else 0)
            out.append(0x5f + width[i])
            out += value.to_bytes(width[i], "big")
    return bytes(out), labels


def effect(code, depth):
    """Stack depth after straight-line code, or None on underflow."""
    for _, name, _ in disassemble(code):
        if name.startswith("push"):
            depth += 1
        elif name.startswith(("dup", "swap")):
            n = int(name[3:] if name[0] == "d" else name[4:]) + (name[0] == "s")
            if depth < n:
                return None
            depth += name[0] == "d"
        else:
            _, needs, gives, _ = OPS[name]
            if depth < needs:
                return None
            depth += gives-needs
    return depth


def disassemble(code):
    pc = 0
    while pc < len(code):
        op = code[pc]
        n = op-0x5f if 0x60 <= op <= 0x7f else 0
        yield pc, NAMES.get(op, f"0x{op:02x}"), int.from_bytes(code[pc+1:pc+1+n], "big") if n else None
        pc += 1+n
