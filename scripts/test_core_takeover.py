"""What the next version no longer accepts, and what its calls cost behind the code of the first one.

    python3 -B scripts/test_core_takeover.py

An upgrade can take away a method, receive(), the payment for a method or the right to call it as a view.
Users of the contract have to learn all of this from the report. A call of the second version also needs
more gas than its own bound says, and every call has to fit a transaction, a plain payment included. On
Anvil each kind of call gets exactly the gas that the report promises after the upgrade.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts"), str(ROOT)]
from backend.core import chain
from backend.core.evm import selector
from core_suite import DRIVER, FAST, accept, need, read_hex, reject

SMALL = ROOT / "tests/core/small"
SAYS = {"PurseV2": (["put()", "receive()"], ["give(uint256) takes no ether any more", "half() is not a view any more"]),
        "PurseV3": (["put()", "give(uint256)", "half()"], [])}
KEEPER, STRANGER = 0xa11ce001, 0xa11ce002
# Calls of each second version: the signature, or None for a selector that no method has, the argument and the ether.
CALLS = {"PurseV2": [("give(uint256)", 5, 0), ("half()", None, 0), (None, None, 0)], "PurseV3": [("receive()", None, 7), (None, None, 0)]}


def promised(node, said, first, second, calls):
    """Upgrade with the promised gas, then make each call with exactly what the report says about it."""
    def send(sender, to, data, gas, value=0):
        tx = {"from": chain.address(sender), "data": "0x" + data.hex(), "gas": hex(gas), "gasPrice": "0x0", "value": hex(value)}
        return node.receipt(node.rpc("eth_sendTransaction", tx if to is None else tx | {"to": chain.address(to)}))

    def call(sender, signature, argument, value, gas):
        data = b"" if signature == "receive()" else selector(signature or "nobody()").to_bytes(4)
        data += b"" if argument is None else argument.to_bytes(32)
        limit = 21_000 + sum(16 if x else 4 for x in data) + gas
        got = send(sender, desk, data, limit, value)
        return int(got["status"], 16) == 1, int(got["gasUsed"], 16) < limit

    for a in KEEPER, STRANGER:
        node.many([("anvil_setBalance", chain.address(a), hex(10**20)), ("anvil_impersonateAccount", chain.address(a))])
    desk, code = (int(send(KEEPER, None, read_hex(folder / "creation.hex"), 5_000_000)["contractAddress"], 16) for folder in (first, second))
    up = said["upgrade"]
    need(call(KEEPER, up["method"], code, 0, up["gas"])[0], "the upgrade fails with the promised gas")
    gas = {row["signature"]: row["gasAfterUpgrade"] for row in said["methods"]} | {None: said["idleAfterUpgrade"]}
    for signature, argument, value in calls:
        worked, left = call(STRANGER, signature, argument, value, gas[signature])
        if signature is None:
            need(not worked and left, "a call without a method runs out of gas and does not end in a revert")
        else:
            need(worked, f"{signature} fails after the upgrade with the promised gas")


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="takeover-") as tmp:
        tmp = Path(tmp)
        first = SMALL / "Purse.hence", tmp / "Purse"
        accept(DRIVER, "build", *first)
        for name, expected in SAYS.items():
            said = accept(DRIVER, "build", SMALL / f"{name}.hence", tmp / name, "--callee", *first)
            up = said["upgrade"]
            need((up["removed"], up["narrowed"]) == expected, f"the report of {name} says {up['removed']} and {up['narrowed']}, expected {expected}")
            own, behind = ({row["signature"]: row[key] for row in said["methods"]} for key in ("gas", "gasAfterUpgrade"))
            need(all(own[m] < behind[m] for m in own), f"{name}: {behind} does not exceed {own} everywhere")
            # A call that no method answers reads no storage. The way through half(), which has no arguments, is not one of them.
            need(said["idle"] < 2100, f"{name}: {said['idle']} gas is stated for a call that no method answers")
            with chain.anvil() as node:
                promised(node, said, first[1], tmp / name, CALLS[name])
        # Here receive() costs the most. The version alone fits this limit, but behind the first one it does not.
        most = max(behind, key=behind.get)
        need(most == "receive()" and own[most] + 53_000 > said["upgrade"]["gas"], "a plain payment should cost more than the upgrade and all methods")
        case = "verify", SMALL / "PurseV3.hence", tmp / "PurseV3", "--callee", *first, *FAST, "--block-gas-limit"
        reject(DRIVER, "a limit below a payment after the upgrade", *case, 21_000 + behind[most] - 1, reasons={"gas"}, goal="after it fit a transaction",
               methods=["setCode(address)"])
        accept(DRIVER, *case, 21_000 + behind[most])
    print("takeover: two reports list what the new version refuses, a plain payment has to fit the limit, and all calls work with the promised gas")


if __name__ == "__main__":
    main()
