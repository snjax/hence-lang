"""Recover zero-value token CALL continuations, independent of the assembler.

The output describes only control flow. Lean checks the same linked bytes, stack,
calldata, method policy, and all return paths against Execution.AbiCall.Site.ack.
"""
from dataclasses import dataclass

if __package__:
    from .generate import jumpdests
else:
    from generate import jumpdests


@dataclass(frozen=True)
class Hint:
    reject: int
    ret: int
    truth: int
    coin: int | None = None
    via: bool = False
    direct: bool = False

    @property
    def mode(self):
        if self.direct:
            return ".direct"
        if self.coin is None:
            return ".strict"
        if self.via:
            return f"(.shared {self.coin} {self.truth})"
        return f"(.optional {self.truth})"

    @property
    def popped(self):
        return 6 if self.direct else 7 + int(self.coin is not None)


def recover(code, pc, stack):
    """Require an ABI-sized window at offset 28 and stack in bottom-first order."""
    def chunk(start, size):
        if not 0 <= start <= len(code) - size:
            raise ValueError(f"truncated CALL helper at pc {start}")
        return code[start:start+size]

    def expect(start, encoded):
        expected = bytes.fromhex(encoded)
        if chunk(start, len(expected)) != expected:
            raise ValueError(f"unexpected CALL helper at pc {start}")

    labels = set(jumpdests(code))

    def label(start):
        if start not in labels:
            raise ValueError(f"invalid CALL destination {start}")
        return start

    expect(pc, "5af1")
    op = chunk(pc+2, 1)[0]
    via = op == 0x61
    direct = op == 0x5f
    if direct:
        coin = None
        truth = pc+2
        reject = chunk(pc+15, 1)[0]
        expect(pc+2, f"5f51600114163d602014161560{reject:02x}57")
    elif op == 0x15:
        coin = None
        reject = chunk(pc+4, 1)[0]
        expect(pc+2, f"1560{reject:02x}57")
        truth = pc+6
    else:
        if via:
            coin = label(int.from_bytes(chunk(pc+3, 2), "big"))
            expect(pc+5, "56")
        else:
            coin = pc+2
        block = chunk(coin, 16)
        reject = block[3]
        truth = label(int.from_bytes(block[13:15], "big"))
        label(truth+16)
        expect(coin, f"5b1560{reject:02x}57503d1561{truth+16:04x}5761{truth:04x}56")

    expect(label(reject), "5b5f5ffd")
    if not direct:
        expect(truth, f"5b3d60201860{reject:02x}575f5160011860{reject:02x}575b56")
    count = 6 if direct else 7 + int(coin is not None)
    if len(stack) < count or len(stack) > 1023:
        raise ValueError(f"invalid CALL stack height at pc {pc}")
    size_out, dest, size, off, value, _ = stack[-6:]
    if ((size_out, dest, off, value) != (32, 0, 28, 0) or
            size is None or size < 4 or size % 32 != 4):
        raise ValueError(f"unexpected CALL window at pc {pc}")
    return Hint(reject, pc+17 if direct else label(stack[-count]), truth, coin, via, direct)
