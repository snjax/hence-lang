#!/usr/bin/env python3
"""What a contract needs of the accounts with its new code and with its library, on Anvil with the rules of Cancun.

The certificate of an upgrade assumes that this account keeps its code, and the report says when it does: if it was
created with the creation code of the package, or in an earlier transaction than the upgrade. Here the condition is
broken. Other creation code runs SELFDESTRUCT through a helper and still installs exactly the certified bytes.
The same condition holds for a library.
"""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = str(ROOT / "scripts"), str(ROOT)
from backend.core import chain, codegen, placement, stock, upgrade
from backend.core.evm import push, selector
from core import specification

KEEPER, STRANGER, FACTORY, HELPER, STORE = 0xa11ce001, 0xa11ce002, 0xfac7, 0xdead, 0x5704e
# Deletes the account that runs it, if this account was created in the same transaction.
DESTRUCT = b"\x5f\xff"
# Runs the code of HELPER, then installs the bytes that STORE has at the moment.
HOSTILE = (b"\x5f\x5f\x5f\x5f" + push(HELPER) + b"\x5a\xf4\x50" + push(STORE) + b"\x3b\x80\x5f\x5f" + push(STORE) + b"\x3c\x5f\xf3")
# Creates a contract from the input by CREATE2 and returns its address.
CREATE = b"\x36\x5f\x5f\x37\x5f\x36\x5f\x5f\xf5\x5f\x52\x60\x20\x5f\xf3"
# Everybody can write the storage of whoever runs this.
THIEF = b"\x60\x2a\x5f\x55\x00"
# A library for which every number is 42.
WRONG = b"\x60\x2a\x5f\x52\x60\x20\x5f\xf3"


def word(n):
    return n.to_bytes(32, "big")


def batch(desk, setter, view):
    """The keeper as a contract. In one transaction it creates a contract from the input, upgrades to it and asks it."""
    return (b"\x36\x5f\x5f\x37\x60\x20\x5f\x36\x5f\x5f" + push(FACTORY) + b"\x5a\xf1\x50"       # address at 0
            + b"\x5f\x51\x60\x20\x52" + push(selector(setter)) + b"\x5f\x52"                    # selector at 28, address at 32
            + b"\x5f\x5f\x60\x24\x60\x1c\x5f" + push(desk) + b"\x5a\xf1\x60\x80\x52"            # 0x80: the upgrade worked
            + b"\x60\x20\x51\x80\x60\xa0\x52\x3b\x60\xc0\x52"                                   # 0xa0: address, 0xc0: size of its code
            + push(selector(view)) + b"\x5f\x52\x5f\x5f\x60\x04\x60\x1c\x5f" + push(desk) + b"\x5a\xf1\x50"
            + b"\x3d\x60\xe0\x52\x60\x80\x60\x80\xa0\x00")                                      # 0xe0: length of an answer


def compiled(name, was=None):
    version = json.loads(specification(ROOT / f"tests/core/small/{name}.hence", "--version"))
    program, places = upgrade.lower(version, was)
    return codegen.compile(program, codegen.Options(packing=False), places=places, library={})


class Trial:
    """A fresh first version whose keeper is KEEPER."""
    def __init__(self, node, one, two):
        self.node, self.two = node, two
        node.many([x for s in (KEEPER, STRANGER) for x in (("anvil_setCode", chain.address(s), "0x"),
                  ("anvil_setBalance", chain.address(s), hex(10**20)), ("anvil_impersonateAccount", chain.address(s)))])
        for a, code in (FACTORY, CREATE), (HELPER, DESTRUCT), (STORE, two.runtime):
            node.rpc("anvil_setCode", chain.address(a), "0x" + code.hex())
        self.desk = int(self.send(KEEPER, None, one.creation)["contractAddress"], 16)

    def send(self, sender, to, data):
        tx = {"from": chain.address(sender), "data": "0x" + data.hex(), "gas": hex(20_000_000), "gasPrice": "0x0"}
        return self.node.receipt(self.node.rpc("eth_sendTransaction", tx if to is None else {**tx, "to": chain.address(to)}))

    def code(self, a):
        return bytes.fromhex(self.node.rpc("eth_getCode", chain.address(a), "latest")[2:])

    def ask(self, signature):
        return self.node.rpc("eth_call", {"to": chain.address(self.desk), "data": "0x" + push(selector(signature))[1:].hex()}, "latest")

    def slot(self, n):
        return int(self.node.rpc("eth_getStorageAt", chain.address(self.desk), hex(n), "latest"), 16)

    def create(self, creation):
        """In a transaction of its own."""
        out = self.node.rpc("eth_call", {"to": chain.address(FACTORY), "data": "0x" + creation.hex()}, "latest")
        self.send(STRANGER, FACTORY, creation)
        return int(out, 16)

    def together(self, creation):
        """Creation and upgrade in one transaction. The upgrade works and the new code answers there."""
        self.node.rpc("anvil_setCode", chain.address(KEEPER), "0x" + batch(self.desk, "setCode(address)", "isOpen()").hex())
        logs = self.send(STRANGER, KEEPER, creation)["logs"]
        assert len(logs) == 1, "the transaction did not reach its end"
        data = bytes.fromhex(logs[0]["data"][2:])
        worked, place, size, answer = (int.from_bytes(data[i:i+32], "big") for i in range(0, 128, 32))
        assert (worked, size, answer) == (1, len(self.two.runtime), 32), (worked, hex(place), size, answer)
        assert self.slot(upgrade.SEAT) == (2 << 160) + place, "the contract names another version"
        return place


def library(node):
    """A contract asks its library at a fixed address. An empty account makes it revert, other code can cheat it."""
    program, _ = stock.lower(json.loads(specification(ROOT / "tests/core/small/SharedRoot.hence")))
    options = codegen.Options(packing=False)
    asked = placement.compile(program, 0x123456, options)[1]
    node.many([x for a, code in ((FACTORY, CREATE), (HELPER, DESTRUCT), (STORE, asked.runtime), (KEEPER, b"")) for x in (
        ("anvil_setCode", chain.address(a), "0x"+code.hex()), ("anvil_setBalance", chain.address(a), hex(10**20)))])
    node.rpc("anvil_impersonateAccount", chain.address(KEEPER))

    def send(to, data):
        tx = {"from": chain.address(KEEPER), "data": "0x"+data.hex(), "gas": hex(16_000_000), "gasPrice": "0x0"}
        r = node.receipt(node.rpc("eth_sendTransaction", tx if to is None else {**tx, "to": chain.address(to)}))
        assert int(r["status"], 16) == 1
        return r

    def place(creation):
        """Where the factory puts a contract."""
        return int(node.rpc("eth_call", {"to": chain.address(FACTORY), "data": "0x"+creation.hex()}, "latest"), 16)

    def contract(at):
        out = placement.compile(program, at, options)[0]
        return int(send(None, out.creation+word(STRANGER))["contractAddress"], 16)

    def root(a, n):
        out = node.rpc("eth_call", {"to": chain.address(a), "data": "0x"+chain.calldata("of(uint256)", n).hex()}, "latest")
        return None if isinstance(out, chain.Reverted) and not out.data else int(out, 16)
    # The creation code of the package. Nobody can take the library away.
    at = place(asked.creation)
    a = contract(at)
    assert root(a, 10**12) is None
    send(FACTORY, asked.creation)
    assert root(a, 10**12) == 10**6
    # Other creation code installs the same bytes, and at the end of the transaction they are gone.
    at = place(HOSTILE)
    a = contract(at)
    send(FACTORY, HOSTILE)
    assert node.rpc("eth_getCode", chain.address(at), "latest") == "0x" and root(a, 10**12) is None
    # Then its creator puts other code there, and the contract trusts it.
    node.many([("anvil_setCode", chain.address(STORE), "0x"+WRONG.hex()), ("anvil_setCode", chain.address(HELPER), "0x00")])
    send(FACTORY, HOSTILE)
    assert root(a, 10**12) == 42


def main():
    one = compiled("Desk")
    two = compiled("DeskV2", json.loads(json.dumps(one.hints)))
    with chain.anvil() as node:
        # The creation code of the package.
        t = Trial(node, one, two)
        place = t.together(two.creation)
        assert t.code(place) == two.runtime and len(t.ask("isOpen()")) == 66
        # Other creation code, in an earlier transaction. The account is gone before the upgrade, which then fails.
        t = Trial(node, one, two)
        place = t.create(HOSTILE)
        assert place and t.code(place) == b""
        upgraded = t.send(KEEPER, t.desk, push(selector("setCode(address)"))[1:] + word(place))
        assert int(upgraded["status"], 16) == 0 and t.slot(upgrade.SEAT) == 0 and len(t.ask("isOpen()")) == 66
        # Other creation code in the same transaction. It installs the certified bytes, and then they disappear.
        t = Trial(node, one, two)
        place = t.together(HOSTILE)
        assert t.code(place) == b"" and t.code(t.desk) == one.runtime
        assert t.ask("isOpen()") == "0x", "the contract still answers"
        # Whoever created the account can put other code there.
        node.rpc("anvil_setCode", chain.address(STORE), "0x" + THIEF.hex())
        before = t.slot(0)
        assert t.create(HOSTILE) == place
        # This account is deleted in the same way, so the helper has to do nothing for once.
        node.rpc("anvil_setCode", chain.address(HELPER), "0x00")
        assert t.create(HOSTILE) == place and t.code(place) == THIEF
        assert int(t.send(STRANGER, t.desk, b"")["status"], 16) == 1 and before != 0x2a == t.slot(0)
    with chain.anvil() as node:
        library(node)
    print("The certified creation code keeps the new version. Other creation code can delete or replace it, "
          "if it runs in the transaction of the upgrade. A contract reverts while its library is missing, and trusts other code there.")


if __name__ == "__main__":
    main()
