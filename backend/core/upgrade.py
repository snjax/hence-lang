"""Code that can be replaced.

The account keeps the code of its first version. The word at `SEAT` names the
version that runs and the address of its code, or is zero. Version `n` starts
with a fixed prologue. If a later version runs, the prologue gives the whole
call to its code by DELEGATECALL. The method that upgrades ends in the second
part of the prologue: it gives the same call to the next code, which changes
the storage and writes its own number, and it fails unless that has happened.

The checker does not follow these two calls. It reads the code with one byte
changed in each part, see `mask`, and a theorem says what the real bytes do
there, for every version and every contract.
"""
from .evm import assemble, push

NAME = "$version"               # the table of the specification, see Hence/Core/Spec/Host.lean
SEAT = (1 << 161) - 1           # the last word below the hashed region
HANDOVER = "$handover"
FORWARD, HANDED, BEGIN = 36, 59, 118
WARDS = {FORWARD: 0xfd, HANDED: 0x00}


def prologue(n):
    """The fixed code before the dispatcher of version `n`."""
    if not 0 < n < 256:
        raise ValueError(f"version {n}")
    seat, later = push(SEAT) + b"\x54", bytes([0x60, n, 0x10])
    return [seat + b"\x80\x60\xa0\x1c" + later + b"\x15", ("ref", "$here"), b"\x57",
            b"\x5f\x5f\x36\x5f\x5f\x37\x36\x5f\x84\x5a\xf4\x3d\x5f\x5f\x3e\x5f\x3d\x91", ("ref", "$fine"), b"\x57\xfd",
            ("label", "$fine"), b"\xf3",
            ("label", HANDOVER), b"\x5f\x5f\x60\x24\x5f\x60\x24\x5f\x5f\x37\x60\x04\x35\x5a\xf4",
            seat + b"\x60\xa0\x1c" + later + b"\x16", ("ref", "$done"), b"\x57\x3d\x5f\x5f\x3e\x3d\x5f\xfd",
            ("label", "$done"), b"\x00", ("label", "$here"), b"\x50"]


def mask(code):
    """The code as the checker reads it: both hand-overs end the call."""
    out = bytearray(code)
    for at, byte in WARDS.items():
        out[at] = byte
    return bytes(out)


def lower(version):
    """The program of a version, from what `core_spec.lean --version` prints."""
    from . import stock
    program, notes = stock.lower(version["host"])
    gate = version["upgradeable"]
    if gate:
        program.version = version["number"]
        for m in program.methods:
            m.handover = m.signature == gate["method"]
    return program, notes


assert len(assemble(prologue(1))[0]) == BEGIN
