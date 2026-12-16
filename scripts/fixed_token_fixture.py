"""Real ERC-20 and call-trace assertions for Fixed token consumers on Cancun."""
import json

from allowance_fixture import ROOT, encode
from run import chain, execute, hexfile
from scenario import signature, word
from static_forward import create


TRUE = "0x"+word(1)


def check_call(frame, kind, sender, target, data, reply="0x", ok=True):
    assert (frame["type"], frame["from"], frame["to"], frame["input"]) == (
        kind, sender, target, data), frame
    assert int(frame.get("value", "0x0"), 16) == 0
    assert frame.get("output", "0x") == reply, frame
    assert frame.get("error") == (None if ok else "execution reverted"), frame
    return frame.get("calls", [])


class TokenChain:
    def __init__(self, rpc):
        self.rpc = rpc
        assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
        self.deployer = rpc.call("eth_accounts")[0]
        self.base = {"from": self.deployer, "gas": hex(1_000_000)}

    def dsl_token(self, package, supply):
        init = hexfile(package / "creation.hex") + bytes.fromhex(word(supply))
        runtime = hexfile(package / "runtime.hex")
        return create(self.rpc, self.deployer, runtime, init, gas=1_000_000)

    def send(self, sender, target, data, *, ok=True, reply="0x", logs=()):
        tx = {**self.base, "from": sender, "to": target, "data": data}
        assert self.rpc.query(tx) == (ok, reply), tx
        receipt = self.rpc.send(tx)
        assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), list(logs)), receipt
        frame = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        return check_call(frame, "CALL", sender, target, data, reply, ok)


class TokenFixture(TokenChain):
    def __init__(self, rpc, package, expected):
        super().__init__(rpc)
        abi = json.loads((package / "abi.json").read_bytes())
        ctor, = (e for e in abi if e["type"] == "constructor")
        assert ctor["stateMutability"] == "nonpayable" and [p["type"] for p in ctor["inputs"]] == ["address"]
        methods = [e for e in abi if e["type"] == "function"]
        assert len(abi) == len(expected)+1 and {
            signature(e): (e["stateMutability"], [o["type"] for o in e["outputs"]]) for e in methods
        } == expected
        signatures = [*expected, "transfer(address,uint256)", "transferFrom(address,address,uint256)",
                      "balanceOf(address)", "approve(address,uint256)", "allowance(address,address)",
                      "ERC20InsufficientAllowance(address,uint256,uint256)",
                      "ERC20InsufficientBalance(address,uint256,uint256)", "ERC20InvalidReceiver(address)"]
        self.tags = {s.split("(")[0]: rpc.keccak(s.encode())[:10] for s in signatures}
        self.topics = {name: rpc.keccak((name+"(address,address,uint256)").encode())
                       for name in ("Approval", "Transfer")}
        self.init, self.runtime = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
        # The real ERC-20 constructor mints to deployer. No storage or code overrides.
        mint = hexfile(ROOT / "backend/token.creation.hex")
        minted = rpc.send(dict(self.base, data="0x"+mint.hex()))
        self.token = minted["contractAddress"]
        assert minted["status"] == "0x1" and rpc.call("eth_getCode", self.token, "latest") == (
            "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex())
        arg = word(self.token)
        for data, value in ((word((1 << 160)+int(self.token, 16)), 0), (arg[:-2], 0), (arg+"00", 0), (arg, 1)):
            execute(rpc, dict(self.base, data="0x"+self.init.hex()+data, value=hex(value)), (False, "0x"))

    def install(self, creator, asset):
        return create(self.rpc, creator, self.runtime, self.init+bytes.fromhex(word(asset)))

    def event(self, name, src, dst, amount):
        return dict(address=self.token, topics=[self.topics[name], "0x"+word(src), "0x"+word(dst)],
                    data="0x"+word(amount))

    def fund(self, dst, amount):
        assert not self.send(self.deployer, self.token, self.tags["transfer"]+encode((dst, amount)), reply=TRUE,
                             logs=[self.event("Transfer", self.deployer, dst, amount)])

    def approve(self, owner, spender, amount):
        assert not self.send(owner, self.token, self.tags["approve"]+encode((spender, amount)), reply=TRUE,
                             logs=[self.event("Approval", owner, spender, amount)])
