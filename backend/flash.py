"""Generate a Cancun lender with one phase word, rechecked by Lean."""
import argparse
import json
from generate import HERE, OPS, Image, lean_module


REPAY = "0x371fd8e6"
LOAN = "0x185cc751"
FEES = "0xa2879e72"
SETTLED = "0x468aeeec0e901c52363552a06c1e39331d44c3cc886eb200af127ded3f380f82"
UNDERPAID = "0xf3ebc384"
ON_FLASH = "0xcabcb5e8"


def runtime():
    code = Image()
    emit = code.emit

    def boolean(name, size, address):
        emit(f"32 0 {size} 28 0 {address} GAS {name}.call: CALL")
        emit(f"ISZERO 32 RETURNDATASIZE LT OR 0 MLOAD 1 XOR OR @reject JUMPI {name}.ok:")

    def balance():
        emit("0x70a08231 0 STORE 256 32 STORE")
        emit("32 0 36 28 30 GAS balance.call: STATICCALL")
        emit("ISZERO 32 RETURNDATASIZE LT OR @reject JUMPI balance.ok:")

    # Phase word: zero for idle, 2^160 for all calls closed, any nonzero
    # address during onFlash. Each write also rejects static execution.
    emit("0 TLOAD DUP1 @active JUMPI")
    emit("idle: POP 4 SIZE LT VALUE OR @reject JUMPI")
    emit(f"route: 0 LOAD 224 SHR DUP1 {FEES} EQ @fees JUMPI")
    emit(f"loan: {LOAN} XOR 68 SIZE LT OR 4 LOAD 160 SHR OR @reject JUMPI")
    emit("begin: 1 160 SHL 0 loan.lock: TSTORE @fund JUMP")
    emit("fees: DEST POP 0 fees.read: SLOAD 0 STORE 32 0 RETURN")
    emit("reject: DEST 0 0 REVERT")

    emit("active: DEST CALLER XOR VALUE OR 36 SIZE LT OR")
    emit(f"0 LOAD 224 SHR {REPAY} XOR OR @reject JUMPI")
    emit("repay: 1 160 SHL 0 repay.lock: TSTORE")
    emit("0x23b872dd 0 STORE CALLER 32 STORE 256 64 STORE 4 LOAD 96 STORE")
    boolean("collect", 100, 30)
    emit("CALLER 0 repay.restore: TSTORE 32 0 RETURN")

    # Memory[96] holds principal, [128] fee, [160] required final balance.
    emit("fund: DEST 36 LOAD DUP1 ISZERO @reject JUMPI")
    emit("96 STORE balance: DEST")
    balance()
    # The first query has touched exactly four words. The second has six.
    # CALL / STATICCALL write only word 0, preserving the size distinction.
    emit("128 MSIZE GT @solvent JUMPI")
    emit("0 MLOAD 36 LOAD GT @reject JUMPI")
    # amount <= cash <= token supply, so the required balance fits.
    emit("1000 36 LOAD DIV 1 ADD DUP1 128 STORE 0 MLOAD ADD 160 STORE")
    emit("0xa9059cbb 0 STORE 4 LOAD 32 STORE 36 LOAD 64 STORE")
    boolean("send", 68, 30)
    # A zero borrower cannot receive a certified Token transfer. Keep a
    # separate check so an abi-only transfer cannot open phase zero.
    emit("4 LOAD DUP1 ISZERO @reject JUMPI 0 open: TSTORE")
    emit(f"{ON_FLASH} 0 STORE 36 LOAD 32 STORE 128 MLOAD 64 STORE")
    boolean("hook", 68, "4 LOAD")
    emit("1 160 SHL 0 close: TSTORE")
    emit("@balance JUMP")
    emit("solvent: DEST 160 MLOAD 0 MLOAD LT @short JUMPI")
    emit("0 SLOAD DUP1 128 MLOAD ADD DUP1 SWAP2 GT @reject JUMPI")
    emit("0 SSTORE")
    emit(f"4 LOAD {SETTLED} 64 96 LOG2")
    emit("0 0 release: TSTORE 32 128 RETURN")
    # Reuse the already present required balance in the error payload.
    emit(f"short: DEST 0 MLOAD 128 STORE {UNDERPAID} 96 STORE 68 124 REVERT")
    OPS.setdefault("STATICCALL", 0xfa)
    return code.link(), code.labels


def artifacts():
    raw, labels = runtime()
    loader = Image()
    loader.emit(f"VALUE @reject JUMPI {len(raw)} DUP1 @runtime 0 CODECOPY 0 RETURN")
    loader.emit("reject: DEST 0 0 REVERT runtime:")
    init = loader.link() + raw
    return {"../FormalEVM/Flash/Code.lean": lean_module("Flash", raw, init, labels["reject"]),
            "flash.creation.hex": "0x" + init.hex() + "\n",
            "flash.runtime.hex": "0x" + raw.hex() + "\n",
            "flash.json": json.dumps(labels, indent=2) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, data in artifacts().items():
        path = HERE / name
        if args.write:
            path.write_text(data)
        elif data != path.read_text():
            raise ValueError("stale artifact " + name)
