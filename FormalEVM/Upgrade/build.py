"""Untrusted Quota V1/V2/V3 assembler and straight-line proof generator."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "backend"), str(ROOT / "scripts")]
from generate import Image, OPS
OPS.update(SWAP3=0x92, DELEGATECALL=0xf4, CALLDATACOPY=0x37)
from segments import boundaries, render


def runtime(second=False, reports=False):
    asm = Image()
    blocks = []

    def block(name, stack, ops):
        asm.emit(f"{name}: {ops} {name}End:")
        blocks.append((name, stack))

    def load():
        asm.emit("SLOAD")

    def store():
        asm.emit("SSTORE STOP")

    if second:
        # Both implementations reach the common methods with the
        # same fee, including on short calldata or nonzero value.
        pending = "" if reports else "bad"
        if not reports:
            block("common", "", "36 SIZE LT VALUE OR")
        block("routeRead", pending, "0 LOAD 224 SHR DUP1 269060821 EQ @readEntry JUMPI")
        more = "more" if reports else "reject"
        stack = ("sig " + pending).strip()
        check = "36 SIZE LT VALUE OR " if reports else ""
        block("routeSpend", stack, f"DUP1 1212101035 XOR @{more} JUMPI")
        block("spendEntry", stack, f"POP {check}@reject JUMPI")
    else:
        block("nonpayable", "", "VALUE @reject JUMPI")
        block("routeRead", "", "0 LOAD 224 SHR DUP1 269060821 EQ @readEntry JUMPI")
        block("routeLimit", "sig", "DUP1 920339381 EQ @limitEntry JUMPI")
        block("routeSwitch", "sig", "DUP1 3579758231 EQ @switchEntry JUMPI")
        block("routeSpend", "sig", "1212101035 XOR 36 SIZE LT OR @reject JUMPI")
        block("spendTag", "", "0")
        load()
        block("spendCheck", "tag", "2 XOR @reject JUMPI")

    if second:
        block("spendKey", "", "CALLER DUP1 ADD 2 ADD DUP1 1 ADD DUP1")
        load()
        block("spendCounter", "spent k cap", "4 LOAD DUP2 ADD SWAP3")
        load()
        block("spendFits", "quota spent k total", "SUB 4 LOAD GT @reject JUMPI")
        store()
        block("readEntry", stack, f"DEST POP {check}4 LOAD SWAP1 DUP2 160 SHR OR @reject JUMPI")
    else:
        block("spendKey", "", "CALLER DUP1 ADD 2 ADD DUP1")
        load()
        block("spendCounter", "quota k", "SWAP1 1 ADD DUP1")
        load()
        block("spendFits", "spent k quota", "DUP1 SWAP3 SUB 4 LOAD GT @reject JUMPI")
        block("spendWrite", "k spent", "SWAP1 4 LOAD ADD SWAP1")
        store()
        block("switchEntry", "sig", "DEST POP 1")
        load()
        block("switchAuth", "who", "CALLER XOR 0")
        load()
        block("switchCheck", "tag who", "1 XOR OR @reject JUMPI")
        block("switchWrite", "", "2 0")
        store()
        block("readEntry", "sig", "DEST POP 4 LOAD DUP1 160 SHR 36 SIZE LT OR @reject JUMPI")

    # Keep the validated address. Read the spent slot first, so SUB
    # consumes the two words in their natural stack order.
    block("readKey", "addr", "DUP1 ADD 2 ADD DUP1 1 ADD")
    load()
    block("readCounter", "spent k", "SWAP1")
    load()
    block("readValue", "quota spent", "SUB 0 STORE MSIZE 0")
    asm.emit("RETURN")

    if reports:
        block("more", "sig", "DEST DUP1 2937324844 EQ @rebaseEntry JUMPI")
        block("routeReport", "sig", "3260853814 XOR 36 SIZE LT VALUE OR OR 4 LOAD SWAP1 DUP2 160 SHR OR @reject JUMPI")
        block("reportAdmin", "addr", "1")
        load()
        block("reportCheck", "who addr", "160 SHR ISZERO @reject JUMPI")
        block("reportKey", "addr", "DUP1 ADD 3 ADD")
        load()
        block("reportValue", "spent", "1000 MUL 0 STORE MSIZE 0")
        asm.emit("RETURN")
        block("rebaseEntry", "sig", "DEST POP")
        block("rebaseAdmin", "", "1")
        load()
        block("rebaseCheck", "who", "CALLER XOR VALUE OR @reject JUMPI")
        block("rebaseMark", "", "CALLER 1 160 SHL ADD 1")
        store()

    asm.emit("reject: DEST 0 0 REVERT")
    # A successful execution ends just past SSTORE, at the implicit STOP.
    if not second:
        block("limitEntry", "sig", "DEST POP 68 SIZE LT 4 LOAD 160 SHR OR @reject JUMPI")
        block("limitAdmin", "", "1")
        load()
        block("limitAuth", "who", "CALLER XOR 0")
        load()
        block("limitCheck", "tag who", f"1 XOR OR {10**24} 36 LOAD GT OR @reject JUMPI")
        block("limitWrite", "", "36 LOAD 4 LOAD DUP1 ADD 2 ADD")
        asm.emit("SSTORE")

    code = asm.link()
    pcs = asm.labels
    fragments = [(name, pcs[name], pcs[name+"End"], args) for name, args in blocks]
    return code, fragments, pcs


def forwarder(first=0x401, second=0x402):
    if not (10 < first < 2**160 and 10 < second < 2**160 and first != second):
        raise ValueError("Expected two distinct implementation addresses outside the precompiles")
    delta = (second - first) % 2**160
    base = (first - delta) % 2**160
    asm = Image()
    asm.emit("SIZE 0 0 CALLDATACOPY 32 0 SIZE 0 0 SLOAD")
    code = asm.link() + bytes([0x73]) + delta.to_bytes(20, "big")
    code += bytes([OPS["MUL"], 0x73]) + base.to_bytes(20, "big")
    asm = Image()
    asm.emit("ADD GAS DELEGATECALL ISZERO 64 JUMPI RETURNDATASIZE 0 RETURN")
    asm.emit("DEST 0 0 REVERT")
    return code + asm.link(), [], {"reject": 64}


def creation(code):
    asm = Image()
    asm.emit("VALUE @reject JUMPI CALLER 1 SSTORE 1 0 SSTORE")
    asm.emit(f"{len(code)} DUP1 @start 0 CODECOPY 0 RETURN reject: DEST 0 0 REVERT start:")
    return asm.link()


def lean_bytes(code):
    rows = [",".join(map(str, code[i:i+24])) for i in range(0, len(code), 24)]
    return "[\n  " + ",\n  ".join(rows) + "]"


def profile(name, folder, assembled):
    namespace = "FormalEVM.Upgrade" + (f".{folder}" if folder else "")
    path = f"{folder}/" if folder else ""
    code, blocks, pcs = assembled
    init = creation(code)
    dest = [pc for pc in boundaries(code) if pc < len(code) and code[pc] == 0x5B][::-1]
    yield f"{name}.runtime.hex", code.hex() + "\n"
    yield f"{name}.init.hex", (init + code).hex() + "\n"
    yield path + "Code.lean", f"""-- Generated by FormalEVM/Upgrade/build.py
import FormalEVM.EVM.Machine

namespace {namespace}

def code : EVM.Bytes := {lean_bytes(code)}

def init : EVM.Bytes := {lean_bytes(init)} ++ code

def reject : Nat := {pcs["reject"]}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem destinations : EVM.jumpdests code = {dest} := by decide +kernel

end {namespace}
"""
    if blocks:
        yield path + "Paths.lean", render(namespace + ".Paths", blocks, code=code,
                imports=(namespace + ".Code", "FormalEVM.Proof.Blocks"))


def outputs():
    yield from profile("quota", "", runtime())
    yield from profile("quota2", "Second", runtime(second=True))
    yield from profile("proxy", "Proxy", forwarder())
    yield from profile("quota3", "Third", runtime(second=True, reports=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--link", nargs=2, type=lambda a: int(a, 0),
                        metavar=("V1", "V2"), help="Print the linked proxy initcode")
    args = parser.parse_args()
    if args.link:
        code, _, _ = forwarder(*args.link)
        print((creation(code) + code).hex())
        raise SystemExit(0)
    for filename, content in outputs():
        path = HERE / filename
        if args.check:
            if path.read_text() != content:
                raise SystemExit("Stale artifact " + filename)
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_text(content)
