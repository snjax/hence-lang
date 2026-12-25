"""The gas bounds hold under the prices of Prague and Osaka too, although the theorem is about Cancun.

    python3 -B scripts/test_core_forks.py

An account can delegate to the code of another one (EIP-7702), and a call to it costs up to 2,600 more. Each call here
gets its bound and the gas of the called code. It has to succeed, for a delegating account it has to need all of it if no
ether is sent.

A transaction pays at least 40 for each byte of data that is not zero, whatever it executes (EIP-7623). So a text can be
too long for the gas limit although 16 per byte and the bound of the method would fit. Needs Anvil. The engine has to be
compiled before.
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


def longest(folder):
    """The longest text for which a method is proved with a gas limit of 100,000, and one byte more."""
    core.tactics("compiled")
    limit, most, wrong = 100_000, 1888, 0
    for length in most, most + 1:
        source, package = folder / f"Note{length}.hence", folder / f"note{length}"
        source.write_text(f"contract Note {{\n  state last: address\n  external take(text: String[{length}]) {{ last = caller }}\n}}\n")
        try:
            core.build(source, package, limit)
            said = "verified"
        except core.Rejected as exc:
            said = ", ".join(row["goal"] for row in exc.open)
        good = said == ("verified" if length == most else f"21000 + 40 * {4 + 64 + 1920} bytes of data ≤ {limit}")
        print(f"a text of {length} bytes: {said}{'' if good else '  WRONG'}", flush=True)
        wrong += not good
    method, = json.loads((folder / f"note{most}/hints.json").read_text())["methods"]
    code = (folder / f"note{most}/runtime.hex").read_text().strip().removeprefix("0x")
    data = bytes.fromhex(method["selector"][2:]) + (32).to_bytes(32, "big") + most.to_bytes(32, "big") + b"a" * most
    old, least = (21000 + sum(full if b else empty for b in data) for full, empty in ((16, 4), (40, 10)))
    assert old + method["gas"]["max"] < least <= limit
    for fork in "prague", "osaka":
        with chain.anvil(fork) as node:
            node.rpc("anvil_setCode", DOOR, "0x" + code)
            call = lambda gas: node.rpc("eth_call", {"from": SENDER, "to": DOOR, "data": "0x" + data.hex(), "gas": hex(gas)}, "latest")
            good = call(least) == "0x"
            try:
                call(least - 1)
                good = False
            except RuntimeError as exc:
                good = good and "gas" in str(exc)
            print(f"{fork}: a call with this text needs {least} gas, not {old + method['gas']['max']}{'' if good else '  WRONG'}", flush=True)
            wrong += not good
    return wrong


def main():
    with TemporaryDirectory(prefix="hence-forks-") as tmp:
        wrong = delegating({name: compiled(source, Path(tmp)) for name, source in SOURCES.items()}) + longest(Path(tmp))
    raise SystemExit(f"{wrong} wrong" if wrong else 0)


if __name__ == "__main__":
    main()
