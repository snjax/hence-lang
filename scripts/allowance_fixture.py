"""Shared Cancun fixture for the Fixed ERC-20 allowance examples."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
_original = sys.path[:]
sys.path[:0] = [str(ROOT / "bench"), str(ROOT)]
from run import chain, execute, hexfile
from scenario import signature, word
from static_forward import create
from test_oracle_cache import callback
# Keep the fixture dependencies available without shadowing scripts/hence_alpha.py
# with bench/hence.py when unittest discovers the next compiler test.
sys.path[:] = _original + [p for p in sys.path if p not in _original]


def standalone(exercise, description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("package", type=Path)
    if not __debug__:
        parser.error("assertions are required")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        exercise(rpc, args.package)


def encode(args):
    return "".join(map(word, args))


class Fixture:
    def __init__(self, rpc, package, *, live, sync):
        self.rpc = rpc
        assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
        abi = json.loads((package / "abi.json").read_bytes())
        assert len(abi) == 4
        assert {(e["type"], e.get("name")):
                (e["stateMutability"], [arg["type"] for arg in e["inputs"]],
                 [out["type"] for out in e.get("outputs", [])]) for e in abi} == {
            ("constructor", None): ("nonpayable", ["address"], []),
            ("function", "stored"): ("view", [], ["uint256"]),
            ("function", "live"): ("view", ["address"]*live, ["uint256"]),
            ("function", "sync"): ("nonpayable", ["address"]*sync, []),
        }
        signatures = [signature(e) for e in abi if e["type"] == "function"]
        signatures += ["approve(address,uint256)", "allowance(address,address)"]
        self.tags = {s.split("(")[0]: rpc.keccak(s.encode())[:10] for s in signatures}
        self.init, self.rt = (hexfile(package / f"{k}.hex") for k in ("creation", "runtime"))
        self.deployer, self.alice, self.bob = rpc.call("eth_accounts")[:3]
        self.base = {"from": self.deployer, "gas": hex(1_000_000)}

        # Use the repository's ERC-20 with its real mint constructor and approvals.
        receipt = rpc.send(dict(self.base, data="0x"+hexfile(ROOT / "backend/token.creation.hex").hex()))
        assert receipt["status"] == "0x1"
        self.token = receipt["contractAddress"]
        code = rpc.call("eth_getCode", self.token, "latest")
        assert code == "0x"+hexfile(ROOT / "backend/token.runtime.hex").hex()
        arg = word(self.token)
        for payload, value in ((word((1 << 160)+int(self.token, 16)), 0), (arg[:-2], 0), (arg+"00", 0), (arg, 1)):
            execute(rpc, dict(self.base, data="0x"+self.init.hex()+payload, value=hex(value)), (False, "0x"))
        self.install(self.token)

    def check(self, saved):
        self.rpc.check([
            ("eth_getStorageAt", [self.cache, "0x0", "latest"], "0x"+word(self.peer)),
            ("eth_getStorageAt", [self.cache, "0x1", "latest"], "0x"+word(saved)),
            *(("eth_call", [{"from": a, "to": self.cache, "data": self.tags["stored"]}, "latest"],
               "0x"+word(saved)) for a in (self.alice, self.bob)),
        ], "allowance cache")

    def install(self, peer):
        self.peer = peer
        self.cache = create(self.rpc, self.deployer, self.rt, self.init+bytes.fromhex(word(peer)))
        self.check(0)

    def allowance(self, owner, spender, amount):
        tx = dict(self.base, to=self.token, data=self.tags["allowance"]+word(owner)+word(spender))
        assert self.rpc.query(tx) == (True, "0x"+word(amount)), tx

    def approve(self, owner, spender, amount, *, origin=None):
        data = self.tags["approve"]+word(spender)+word(amount)
        tx = {**self.base, "from": origin or owner, "to": owner if origin else self.token, "data": data}
        assert self.rpc.query(tx) == (True, "0x"+word(1))
        assert self.rpc.send(tx)["status"] == "0x1"
        self.allowance(owner, spender, amount)

    def invoke(self, caller, name, args, pair, reply, *, origin=None, tail="", reverted=False):
        """Compare the child call to an independently specified (owner, spender) pair."""
        data = self.tags[name]+encode(args)+tail
        tx = {**self.base, "from": origin or caller, "to": caller if origin else self.cache, "data": data}
        ok = not reverted and len(reply) == 66
        expected = reply if ok and name == "live" else "0x"
        assert self.rpc.query(tx) == (ok, expected), tx
        receipt = self.rpc.send(tx)
        assert (receipt["status"], receipt["logs"]) == (hex(int(ok)), []), receipt
        frame = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        if origin:
            frame, = frame["calls"]
        assert (frame["type"], frame["from"], frame["to"], frame["input"]) == (
            "CALL", caller, self.cache, data), frame
        assert frame.get("output", "0x") == expected
        assert frame.get("error") == (None if ok else "execution reverted"), frame
        child, = frame["calls"]
        assert (child["type"], child["from"], child["to"], child["input"]) == (
            "STATICCALL", self.cache, self.peer, self.tags["allowance"]+encode(pair)), child
        assert child.get("output", "0x") == reply, child
        assert child.get("error") == ("execution reverted" if reverted else None), child
        return child.get("calls", [])

    def reject(self, data, value=0):
        # execute checks an empty revert and a trace with no child calls.
        execute(self.rpc, dict(self.base, to=self.cache, data=data, value=hex(value)), (False, "0x"))

    def callbacks(self, *, owner, live, sync):
        """Exercise exact return width and nested reads under the transient guard."""
        self.install(create(self.rpc, self.deployer, callback(self.tags["stored"])))
        prior = 0
        for size in (32, 0, 31, 33, 64, 255, 32):
            execute(self.rpc, dict(self.base, to=self.peer, data="0x"+word(size)), (True, "0x"))
            for name, args in (("live", live), ("sync", sync)):
                view = name == "live"
                pair = (owner, live[1] if view and live else self.cache)
                reply = word(99) if size == 255 else word(size + int(view)).ljust(2*size, "0")[:2*size]
                nested, = self.invoke(self.bob, name, args, pair, "0x"+reply, reverted=size == 255)
                assert (nested["type"], nested["from"], nested["to"], nested["input"]) == (
                    "STATICCALL", self.peer, self.cache, self.tags["stored"]), nested
                assert nested.get("error") == (None if view else "execution reverted")
                assert nested.get("output", "0x") == ("0x"+word(prior) if view else "0x")
                if not view and size == 32:
                    prior = 32
                self.check(prior)
