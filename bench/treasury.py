"""Record direct Treasury transaction receipts from the Fixed ERC-20 integration test."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from auto_compare import ROOT, digest
from fixed_profile import RESULTS, package
from run import chain, check_gas_schedule, execute, hexfile, toolchain, word
from scenario import signature

sys.path.insert(0, str(ROOT / "scripts"))
from test_fixed_treasury import exercise


def measure(rpc, path, abi, init):
    signatures = [signature(entry) for entry in abi if entry["type"] == "function"]
    tags = {rpc.keccak(s.encode())[:10]: s.split("(")[0] for s in signatures}
    start = int(rpc.call("eth_blockNumber"), 16)
    exercise(rpc, path)
    users = rpc.call("eth_accounts")
    rows = ["block\tmethod\tcaller_index\tinput_bytes\tvalue_wei\tstatus\tgas"]
    client = None

    def append(block, method, tx, data, receipt):
        status = "success" if receipt["status"] == "0x1" else "revert"
        gas = int(receipt["gasUsed"], 16)
        rows.append("\t".join(map(str, (block-start, method, users.index(tx["from"]),
                                       len(data), int(tx["value"], 16), status, gas))))

    # Inspect mined transactions independently. The fixture also creates a
    # forwarder and sends ERC-20 setup transactions that do not enter these rows.
    end = int(rpc.call("eth_blockNumber"), 16)
    for block in range(start+1, end+1):
        tx, = rpc.call("eth_getBlockByNumber", hex(block), True)["transactions"]
        data = bytes.fromhex(tx["input"][2:])
        if not tx.get("to") and data.startswith(init):
            receipt = rpc.call("eth_getTransactionReceipt", tx["hash"])
            append(block, "deploy", tx, data, receipt)
            if receipt["status"] == "0x1":
                assert client is None
                client = receipt["contractAddress"]
        elif client and tx.get("to") == client:
            method = tags.get(tx["input"][:10], "unmatched")
            append(block, method, tx, data, rpc.call("eth_getTransactionReceipt", tx["hash"]))

    # The fixture checks readbacks via eth_call. Measure a real view transaction too.
    assert client and int(rpc.call("eth_getStorageAt", client, "0x2", "latest"), 16) == 20
    data = rpc.keccak(b"stored()")[:10]
    tx = {"to": client, "data": data, "value": "0x0", "gas": hex(100000), "from": users[0]}
    receipt = execute(rpc, tx, (True, "0x"+word(20).hex()))
    append(int(receipt["blockNumber"], 16), "stored", tx, bytes.fromhex(data[2:]), receipt)
    return "\n".join(rows)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--write", action="store_true")
    flags.add_argument("--check", action="store_true")
    parser.add_argument("--package", type=Path, help="verify an existing Treasury package")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    version = toolchain.activate()["anvil"]
    with TemporaryDirectory() as tmp:
        path = args.package.resolve() if args.package else Path(tmp) / "Treasury"
        source, facts, abi, init, rt = package("Treasury", path, bool(args.package), "fixed")
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            calls = measure(rpc, path, abi, init)
        report = dict(anvil=version, hardfork="Cancun", source_sha256=source, native_decide_facts=facts,
                      init_bytes=len(init), runtime_bytes=len(rt), init_sha256=digest(init), runtime_sha256=digest(rt),
                      token_sha256={k: digest(hexfile(ROOT / f"backend/token.{k}.hex")) for k in ("creation", "runtime")},
                      assumptions=json.loads((path / "assumptions.json").read_bytes()))
    for name, text in (("measurements.json", json.dumps(report, indent=2)+"\n"), ("calls.tsv", calls)):
        dest = RESULTS / "treasury" / name
        if args.write:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text)
        elif dest.read_text() != text:
            raise SystemExit(f"measurement differs from {dest}")
    print(f"Treasury {len(rt)} bytes, {len(calls.splitlines())-1} receipts")


if __name__ == "__main__":
    main()
