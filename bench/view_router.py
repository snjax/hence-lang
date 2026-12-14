"""Run arbitrary view-router packages against untrusted peers on Cancun Anvil."""
import argparse
import json
from pathlib import Path

from run import chain, check_gas_schedule, isolated, toolchain, word
from static_forward import FIRST, create, deploy, peers, validate


def check(rpc, folder):
    report = json.loads((folder / "assumptions.json").read_text())
    if report["target"] != FIRST:
        raise ValueError(f"build {folder} with --at {FIRST} for Anvil's first CREATE")
    rows = report["methods"]
    signatures = {}
    for i, row in enumerate(rows, 1):
        n = len(row["arguments"])
        signature = f"{row['method']}({','.join(['uint256']*n)})"
        tag = bytes.fromhex(rpc.keccak(signature.encode())[2:10])
        assert row["selector"] == int.from_bytes(tag, "big") and tag not in signatures
        signatures[tag] = i, n
    unknown = next(i.to_bytes(4, "big") for i in range(len(rows)+1)
                   if i.to_bytes(4, "big") not in signatures)
    sender = rpc.call("eth_accounts")[0]
    count = sent = ok = assumed = 0
    for label, code in peers(False):
        with isolated(rpc):
            assert create(rpc, sender, code) == FIRST
            address = deploy(rpc, sender, folder)
            for warm in (False, True):
                cases = [(unknown + word(0), 0)]
                for tag, (_, n) in signatures.items():
                    head = tag + b"".join(word(k+1) for k in range(n))
                    cases.extend(((head, 0), (head + b"tail", 0)))
                    if label == 32:
                        cases.extend(((head[:-1], 0), (head, 1)))
                for data, value in cases:
                    index, n = signatures.get(data[:4].ljust(4, b"\0"), (0, 0))
                    entered = bool(index and len(data) >= 4 + 32*n and not value)
                    denied = 11 + (22*index + 27 if index else 22*len(rows)) + 5
                    tx = {"from": sender, "to": address, "gas": hex(500_000),
                          "data": "0x" + data.hex(), "value": hex(value)}
                    if warm:
                        tx["accessList"] = [dict(address=FIRST, storageKeys=[])]
                    # Test peer returns the width of the received ABI head.
                    # This must work even if it contradicts the declared premise.
                    success = validate(rpc, address, label, n, tx, data, entered, warm, None,
                                       debit=22*index - 6, denied=denied)
                    count += 1
                    sent += int(entered)
                    ok += success
                    if success and rows[index-1]["mode"] == "assumed":
                        assumed += 1
    print(f"{count} cases, {sent} static calls, {ok} successes, "
          f"{assumed} successful replies on assumed methods, {ok} lower-budget controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    with chain.anvil() as node:
        check_gas_schedule(node)
        check(node, args.package)
