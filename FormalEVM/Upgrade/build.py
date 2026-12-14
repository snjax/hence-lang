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

    # Reject short calls (including empty fallback) before the first branch.
    block("nonpayable", "", "VALUE 4 SIZE LT OR @reject JUMPI")
    if not second:
        block("routeSwitch", "", "0 LOAD 224 SHR DUP1 3579758231 EQ @switchEntry JUMPI")
        block("routeRead", "sig", "DUP1 269060821 EQ @readEntry JUMPI")
        block("routeLimit", "sig", "DUP1 920339381 EQ @limitEntry JUMPI")
    else:
        block("routeRead", "", "0 LOAD 224 SHR DUP1 269060821 EQ @readEntry JUMPI")
    block("routeSpend", "sig", "DUP1 1212101035 EQ @spendEntry JUMPI")
    if reports:
        block("routeRebase", "sig", "DUP1 2937324844 EQ @rebaseEntry JUMPI")
        block("routeReport", "sig", "DUP1 3260853814 EQ @reportEntry JUMPI")
    asm.emit("reject: DEST 0 0 REVERT")

    if not second:
        block("switchEntry", "sig", "DEST POP 1")
        load()
        block("switchAuth", "who", "CALLER XOR 0")
        load()
        block("switchCheck", "tag who", "1 XOR OR @reject JUMPI")
        block("switchWrite", "", "2 0")
        store()

    block("readEntry", "sig", "DEST POP 36 SIZE LT 4 LOAD 160 SHR OR @reject JUMPI")
    block("readKey", "", "4 LOAD DUP1 ADD 2 ADD DUP1")
    load()
    block("readCounter", "quota k", "SWAP1 1 ADD")
    load()
    block("readValue", "spent quota", "SWAP1 SUB 0 STORE 32 0")
    asm.emit("RETURN")

    if not second:
        block("limitEntry", "sig", "DEST POP 68 SIZE LT 4 LOAD 160 SHR OR @reject JUMPI")
        block("limitAdmin", "", "1")
        load()
        block("limitAuth", "who", "CALLER XOR 0")
        load()
        block("limitCheck", "tag who", f"1 XOR OR {10**24} 36 LOAD GT OR @reject JUMPI")
        block("limitWrite", "", "36 LOAD 4 LOAD DUP1 ADD 2 ADD")
        store()

    block("spendEntry", "sig", "DEST POP 36 SIZE LT @reject JUMPI")
    if not second:
        block("spendTag", "", "0")
        load()
        block("spendCheck", "tag", "2 XOR @reject JUMPI")
    block("spendKey", "", "CALLER DUP1 ADD 2 ADD DUP1")
    load()
    block("spendCounter", "quota k", "SWAP1 1 ADD DUP1")
    load()
    # SUB is exact by the state invariant. Only add once we know it fits.
    block("spendFits", "spent k quota", "DUP1 SWAP3 SUB 4 LOAD GT @reject JUMPI")
    block("spendWrite", "k spent", "SWAP1 4 LOAD ADD SWAP1")
    store()

    if reports:
        # Upgrade once. In V2 slot 1 is the admin address, hence bit 160 is free.
        # The caller check also rejects every repeat because CALLER is a 160-bit value.
        block("rebaseEntry", "sig", "DEST POP 1")
        load()
        block("rebaseCheck", "who", "CALLER XOR @reject JUMPI")
        block("rebaseMark", "", "CALLER 1 160 SHL ADD 1")
        store()
        block("reportEntry", "sig", "DEST POP 36 SIZE LT 4 LOAD 160 SHR OR @reject JUMPI")
        block("reportAdmin", "", "1")
        load()
        block("reportCheck", "who", "160 SHR ISZERO @reject JUMPI")
        block("reportKey", "", "4 LOAD DUP1 ADD 3 ADD")
        load()
        block("reportValue", "spent", "1000 MUL 0 STORE 32 0")
        asm.emit("RETURN")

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
