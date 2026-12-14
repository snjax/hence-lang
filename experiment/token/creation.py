"""Reproduce the nonpayable constructor, keeping both benchmark images frozen."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def image():
    abi = json.loads((ROOT / "erc20/abi.json").read_text())
    constructors = [item for item in abi if item["type"] == "constructor"]
    if constructors != [dict(type="constructor", inputs=[], stateMutability="nonpayable")]:
        raise ValueError("unexpected constructor ABI")
    source = bytes.fromhex((ROOT / "dispatch/erc20.creation.hex").read_text().strip()[2:])
    runtime = bytes.fromhex((ROOT / "dispatch/erc20.runtime.hex").read_text().strip()[2:])
    init = bytearray(source.removesuffix(runtime))
    if len(init) != 101 or init[:5].hex() != "3315605757" or init[-1] != 0xfe or init[0x52] != len(init):
        raise ValueError("unexpected constructor layout")
    # Route non-zero CALLVALUE to an empty REVERT. The only original jump
    # destination and the code offset are absolute and need relocation.
    guard = bytes([0x34, 0x60, 4 + len(init) - 1, 0x57])
    abort = bytes([0x5b, 0x5f, 0x80, 0xfd])
    init[3] += len(guard)
    init[0x52] += len(guard) + len(abort) - 1
    return "0x" + (guard + init[:-1] + abort + runtime).hex() + "\n"


if __name__ == "__main__":
    path = HERE / "creation.hex"
    data = image()
    if sys.argv[1:] == ["--write"]:
        path.write_text(data)
    elif path.read_text() != data:
        raise ValueError("constructor image mismatch")
