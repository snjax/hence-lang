"""Emit the borrower used by the compositional Lean proof and Cancun checks."""
import argparse
import json
from flash import FEES, REPAY, ON_FLASH
from generate import HERE, OPS, Image, lean_module


def runtime():
    code = Image()
    emit = code.emit
    OPS.setdefault("STATICCALL", 0xfa)
    # Only the lender can initiate a callback. The borrower has already
    # approved the lender. The test probes a forbidden read while active.
    emit("256 CALLER XOR VALUE OR 68 SIZE LT OR")
    emit(f"0 LOAD 224 SHR {ON_FLASH} XOR OR @reject JUMPI")
    emit(f"probe: {FEES} 0 STORE 0 32 STORE 0 0 4 28 256 probe.gas: GAS probe.call: STATICCALL")
    emit("@reject JUMPI")
    for name, offset in [("principal", 4), ("fee", 36)]:
        emit(f"{name}: {REPAY} 0 STORE {offset} LOAD 32 STORE")
        emit(f"0 0 36 28 0 256 {name}.gas: GAS {name}.call: CALL ISZERO @reject JUMPI")
    emit("done: 1 0 STORE 32 0 ret: RETURN")
    emit("reject: DEST 0 0 rev: REVERT")
    return code.link(), code.labels


def artifacts():
    raw, labels = runtime()
    loader = Image()
    loader.emit(f"VALUE @reject JUMPI {len(raw)} DUP1 @runtime 0 CODECOPY 0 RETURN")
    loader.emit("reject: DEST 0 0 REVERT runtime:")
    init = loader.link() + raw
    module = lean_module("Flash.Client", raw, init, labels["reject"])
    return {"../FormalEVM/Flash/ClientCode.lean": module.replace("flash.client.py", "flash_client.py"),
            "flash_client.creation.hex": "0x" + init.hex() + "\n",
            "flash_client.runtime.hex": "0x" + raw.hex() + "\n",
            "flash_client.json": json.dumps(labels, indent=2) + "\n"}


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
