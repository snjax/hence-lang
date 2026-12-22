"""Propose a bounded relay for a pair of closed, static Auto interfaces.

The Auto upgrade verifier checks this proposal against the two sources and
the emitted runtime. Reader and funded certificates use full forwarding.
"""
from dataclasses import dataclass, field
from pathlib import Path
import sys

import auto_proxy
from account_proxy import Config
from segments import boundaries

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
try:
    from backend.proxy_widths import length_block, synthesize
finally:
    sys.path.pop(0)


@dataclass(frozen=True)
class Layout:
    mode: str
    cells: bytes
    base: int = 0
    block: bytes = field(init=False, repr=False)

    def __post_init__(self):
        if type(self.base) is not int or self.base not in (0, 5):
            raise ValueError("expected a plain or gated proxy")
        object.__setattr__(self, "block", length_block(self.mode, self.cells))

    @classmethod
    def propose(cls, first, second, *, base=0):
        return cls(*synthesize(first, second), base)

    @property
    def shift(self):
        # Replace eight bytes with PUSH1 width, PUSH0, the length block
        # and DUP1 PUSH0 PUSH0 CALLDATACOPY. One copy length stays on stack.
        return len(self.block) - 1

    @property
    def extra_gas(self):
        # Block + DUP1 - two CALLDATASIZE, for unchanged copy lengths.
        return (41 if self.mode == "high" else 47) + 3 - 4

    @property
    def delegate_pc(self):
        return self.base + 71 + self.shift

    @property
    def reject(self):
        return self.delegate_pc + 8

    @property
    def admin_pc(self):
        return self.delegate_pc + 12

    def failure_pc(self, wide):
        return self.reject + 40 if wide else self.reject

    @property
    def entry(self):
        if self.base:
            raise ValueError("migration requires the plain relay")
        return auto_proxy.ENTRY + self.shift

    def _link(self, prefix, wide):
        """Relocate the relay's static jumps only, never the migration body."""
        start, end = self.base + 14, self.base + 22
        width = bytes([100 if wide else 32])
        if prefix[start:end] != bytes.fromhex("365f5f3760") + width + b"\x5f\x36":
            raise ValueError("unexpected proxy copy sequence")
        code = bytearray(prefix)
        pcs = list(boundaries(prefix))
        if pcs[-1] != len(prefix):
            raise ValueError("truncated proxy instruction")
        labels = {pc for pc in pcs[:-1] if pc >= end and prefix[pc] == 0x5b}
        for prev, pc in zip(pcs[:-2], pcs[1:-1], strict=True):
            if prefix[pc] in (0x56, 0x57):
                if prefix[prev] != 0x60 or prefix[prev+1] not in labels:
                    raise ValueError("unresolved proxy jump")
                code[prev+1] += self.shift
        code[start:end] = (b"\x60" + width + b"\x5f" + self.block
                           + bytes.fromhex("805f5f37"))
        return bytes(code)

    def relay(self, admin, first, second, wide=False):
        legacy = Config.runtime_for(admin, first, second, wide, gated=bool(self.base))
        return self._link(legacy, wide)

    def prefix(self, admin, first, second, wide=True):
        """Migration header through the one-time version guard."""
        return self._migration(auto_proxy.prefix(admin, first, second, wide), wide)

    def runtime(self, addresses, body):
        """Keep the original migration and its final version commit verbatim."""
        return self._migration(auto_proxy.runtime(addresses, body), True)

    def _migration(self, legacy, wide):
        suffix = legacy[auto_proxy.ENTRY:]
        if self.entry + len(suffix) > 24576:
            raise ValueError("migration proxy exceeds the runtime size limit")
        return self._link(legacy[:auto_proxy.ENTRY], wide) + suffix
