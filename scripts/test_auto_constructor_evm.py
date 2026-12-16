"""Replay Auto's certified deployment limits on the pinned Cancun Anvil.

Opt in with python3 -B scripts/test_auto_constructor_evm.py. The gas statement
covers exact-width arguments (including dirty words) and zero value. Variable
access-list charges are additional. Test wrong lengths separately, without a cap.
"""
from functools import partial
from hashlib import sha256
import json

from test_auto_gas_evm import MAX, hexfile, intrinsic, run_examples, word
from run import isolated


class Constructor:
    def __init__(self, rpc, folder, report):
        self.rpc = rpc
        self.init = hexfile(folder / "creation.hex")
        self.runtime = hexfile(folder / "runtime.hex")
        creation = report["creation"]
        assert sha256(self.init).hexdigest() == creation["initSha256"]
        assert sha256(self.runtime).hexdigest() == report["runtimeSha256"]
        abi = json.loads((folder / "abi.json").read_text())
        inputs = [r["inputs"] for r in abi if r["type"] == "constructor"]
        assert len(inputs) <= 1
        self.types = tuple(x["type"] for x in (inputs[0] if inputs else ()))
        assert type(creation["inputs"]) is int and creation["inputs"] == len(self.types)
        self.cap = creation["gas"]
        assert type(self.cap) is int and self.cap > 0
        self.peak = self.rejections = 0

    def deploy(self, sender, *args, valid=True, access=()):
        assert len(args) == len(self.types)
        data = self.init + bytes.fromhex("".join(map(word, args)))
        fee = sum(2400 + 1900 * len(item["storageKeys"]) for item in access)
        limit = self.cap + fee
        tx = {"from": sender, "data": "0x" + data.hex(), "gas": hex(limit)}
        if access:
            tx["accessList"] = access
        receipt = self.rpc.send(tx)
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {
            "disableMemory": True, "disableStack": True, "disableStorage": True})
        steps = trace["structLogs"]
        assert receipt["status"] == hex(int(valid)) and trace["failed"] == (not valid)
        assert steps[-1]["op"] == ("RETURN" if valid else "REVERT"), steps[-1]
        assert not receipt["logs"]
        # Creation includes transaction overhead, the initcode word charge
        # and, only on success, the runtime code deposit.
        base = intrinsic(data) + 32000 + 2 * ((len(data) + 31) // 32) + fee
        assert steps[0]["gas"] == limit - base
        spent = base + sum(step["gasCost"] for step in steps)
        if valid:
            spent += 200 * len(self.runtime)
            addr = receipt["contractAddress"]
            assert self.rpc.call("eth_getCode", addr, "latest") == "0x" + self.runtime.hex()
        else:
            self.rejections += 1
            assert trace["returnValue"] == "0x"
            assert all(step["op"] != "SSTORE" for step in steps)
            addr = None
        assert spent == int(receipt["gasUsed"], 16) <= limit, (spent, receipt["gasUsed"], limit)
        self.peak = max(self.peak, spent - fee)
        return addr, spent

    def expect(self, addr, signature, result, *args):
        data = self.rpc.keccak(signature.encode())[:10] + "".join(map(word, args))
        assert self.rpc.query({"to": addr, "data": data}) == (True, "0x" + word(result))

    def wrong_width(self, sender):
        # Canonical distinct words so only the size guard can reject them.
        args = "".join(word(i + 1) for i in range(len(self.types)))
        for suffix in (args[:-2], args + "00"):
            tx = {"from": sender, "data": "0x" + self.init.hex() + suffix}
            assert self.rpc.query(tx) == (False, "0x")


def owner(c, sender, other):
    assert not c.types
    with isolated(c.rpc):
        addr, cold = c.deploy(sender)
        c.expect(addr, "owner()", sender)
    # Repeat the exact creation at the same address. Duplicate entries are
    # charged twice but can warm the first SSTORE only once.
    slot = {"address": addr, "storageKeys": ["0x" + word(0)]}
    again, warm = c.deploy(sender, access=[slot, slot])
    assert addr == again and warm == cold + 2 * (2400 + 1900) - 2100
    c.expect(again, "owner()", sender)


def guardian(c, sender, other):
    assert c.types == ("address",)
    for value in (0, other, 2**160 - 1):
        addr, _ = c.deploy(sender, value)
        c.expect(addr, "owner()", value)
    c.deploy(sender, 2**160 + int(other, 16), valid=False)
    c.deploy(sender, MAX, valid=False)


def initial(c, sender, other):
    assert c.types == ("uint256",)
    for value in (0, MAX):
        addr, _ = c.deploy(sender, value)
        c.expect(addr, "heldNow()", value)


def grant(c, sender, other, *, shared=False):
    assert c.types == ("address", "address")
    for x, y in ((sender, other), (0, 2**160 - 1)):
        addr, _ = c.deploy(sender, x, y)
        for account, expected in ((x, 40), (y, 60), (1, 0)):
            c.expect(addr, "pointsOf(address)", expected, account)
    for who in (sender, 0):
        addr, _ = c.deploy(sender, who, who, valid=shared)
        if shared:
            c.expect(addr, "pointsOf(address)", 100, who)
    for x, y in ((2**160 + 1, 2), (1, MAX)):
        c.deploy(sender, x, y, valid=False)


EXAMPLES = {"Owner": owner, "Guardian": guardian, "Initial": initial, "Grant": grant,
            "SharedGrant": partial(grant, shared=True)}


def check_constructor(rpc, name, folder, report):
    c = Constructor(rpc, folder, report)
    a, b = rpc.call("eth_accounts")[:2]
    for sender, other in ((a, b), (b, a)):
        EXAMPLES[name](c, sender, other)
    if c.types:
        c.wrong_width(a)
    print(f"{name} max deployment before accessFee {c.peak}, "
          f"limit {c.cap}, exact-width reverts {c.rejections}")


if __name__ == "__main__":
    run_examples(EXAMPLES, check_constructor)
