"""The gas bounds hold under the prices of Prague and Osaka too, although the theorem is about Cancun.

    python3 -B scripts/test_core_forks.py

An account can delegate to the code of another one (EIP-7702), and a call to it costs up to 2,600 more. Each call here
gets its bound and the gas of the called code. It has to succeed, for a delegating account it has to need all of it if no
ether is sent. Needs Anvil. The engine has to be compiled before.
"""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT)]
import core
from backend.core import chain, codegen, upgrade

SOURCES = {
    "a static call": "interface Bell { view ring(): UInt }\ncontract Door {\n  endpoint Any using Bell\n"
                     "  external view visit(who: Any) {\n    let n = call who.ring()\n    return n\n  }\n}\n",
    "a call": "interface Bell { ring() }\ncontract Door {\n  endpoint Any using Bell\n  external visit(who: Any) { call who.ring() }\n}\n",
    "a call with ether": "contract Door {\n  external payable visit(who: address, amount: UInt) {\n    require amount <= self.balance\n"
                         "    send(who, amount)\n  }\n}\n",
}
DOOR, BELL, PERSON, NOBODY, SENDER = (chain.address(x) for x in (0xA1A1A1, 0xB2B2B2, 0xC3C3C3, 0xE7E7E7, 0xD4D4D4))
RING, USES = "602a5f5260205ff3", 16      # returns 42


def compiled(source, folder):
    path = folder / "Door.hence"
    path.write_text(source)
    program, places = upgrade.lower(json.loads(core.specification(path, "--version")), None)
    return codegen.compile(program, codegen.Options(packing=False), places=places, library={})


def succeeds(node, data, gas):
    start = node.rpc("evm_snapshot")
    receipt = node.receipt(node.rpc("eth_sendTransaction", {"from": SENDER, "to": DOOR, "data": "0x" + data.hex(), "gas": hex(gas), "gasPrice": "0x0"}))
    node.revert(start)
    return int(receipt["status"], 16) == 1


def delegating(images):
    wrong = 0
    for fork in "prague", "osaka":
        with chain.anvil(fork) as node:
            node.many([("anvil_setCode", BELL, "0x" + RING), ("anvil_setCode", PERSON, "0xef0100" + BELL[2:]),
                       ("anvil_setBalance", SENDER, hex(10**20)), ("anvil_impersonateAccount", SENDER)])
            for name, image in images.items():
                node.many([("anvil_setCode", DOOR, "0x" + image.runtime.hex()), ("anvil_setBalance", DOOR, hex(10**20))])
                method, = image.hints["methods"]
                pays = name == "a call with ether"
                for who, target, uses in ("a contract", BELL, USES), ("a delegating account", PERSON, USES), ("a new account", NOBODY, 0):
                    if target == NOBODY and not pays:
                        continue        # it gives no answer
                    data = bytes.fromhex(method["selector"][2:] + target[2:].zfill(64) + (f"{5:064x}" if pays else ""))
                    gas = 21000 + sum(16 if b else 4 for b in data) + method["gas"]["max"] + uses
                    good = succeeds(node, data, gas)
                    if target == PERSON and not pays:
                        good = good and not succeeds(node, data, gas - 1)
                    print(f"{fork}, {name} to {who}: the bound {method['gas']['max']} {'is right' if good else 'is WRONG'}", flush=True)
                    wrong += not good
    return wrong


def main():
    with TemporaryDirectory(prefix="hence-forks-") as tmp:
        wrong = delegating({name: compiled(source, Path(tmp)) for name, source in SOURCES.items()})
    raise SystemExit(f"{wrong} wrong" if wrong else 0)


if __name__ == "__main__":
    main()
