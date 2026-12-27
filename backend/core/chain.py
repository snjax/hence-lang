"""Anvil client and a differential runner comparing bytecode with the interpreter."""
from contextlib import contextmanager
import ctypes
from functools import cached_property
import http.client
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import time

from . import interp
from .evm import selector

ANVIL = shutil.which("anvil") or str(Path.home() / ".foundry/bin/anvil")
START = 1_800_000_000


class Reverted(Exception):
    def __init__(self, data):
        self.data = data


class Node:
    def __init__(self, port):
        self.conn = http.client.HTTPConnection("127.0.0.1", port, timeout=60)
        self.now = START+1000
        self.floored = 0        # calls that got more gas than promised, see `charges_floor`

    def many(self, calls):
        """Batch of (method, *params). Reverts come back as Reverted objects."""
        body = [{"jsonrpc": "2.0", "id": i, "method": m, "params": p} for i, (m, *p) in enumerate(calls)]
        self.conn.request("POST", "/", json.dumps(body), {"Content-Type": "application/json"})
        replies = sorted(json.loads(self.conn.getresponse().read()), key=lambda r: r["id"])
        out = []
        for r in replies:
            if "error" in r:
                e = r["error"]
                if e.get("code") == 3 or "revert" in e.get("message", ""):
                    out.append(Reverted(bytes.fromhex((e.get("data") or "0x")[2:])))
                    continue
                raise RuntimeError(e)
            out.append(r["result"])
        return out

    def rpc(self, *call):
        return self.many([call])[0]


    def receipt(self, tx):
        """Mining finishes shortly after the transaction hash is returned."""
        stop = time.monotonic() + 60
        while time.monotonic() < stop:
            r = self.rpc("eth_getTransactionReceipt", tx)
            if r:
                return r
            time.sleep(0.001)
        raise TimeoutError(f"no receipt for {tx}")

    def revert(self, snapshot):
        """Go back to a snapshot. Anvil shows a receipt before it clears the transaction from its pool. If the chain
        went back in between, the clearing would remove the next transaction with the same sender and nonce."""
        stop = time.monotonic() + 60
        while int(self.rpc("txpool_status")["pending"], 16):
            if time.monotonic() > stop:
                raise TimeoutError("a transaction is still waiting to be mined")
            time.sleep(0.001)
        if self.rpc("evm_revert", snapshot) is not True:
            raise RuntimeError(f"no snapshot {snapshot}")

    @cached_property
    def charges_floor(self):
        """Whether this node charges the least price of calldata from Prague although it runs Cancun. Some versions of Anvil do,
        the pinned one does not."""
        start, person = self.rpc("evm_snapshot"), address(0x5E4DE4)
        self.rpc("anvil_impersonateAccount", person)
        used = int(self.receipt(self.rpc("eth_sendTransaction", {
            "from": person, "to": address(0xE0A0E0), "data": "0x" + "ff" * 32, "gas": hex(100_000), "gasPrice": "0x0"}))["gasUsed"], 16)
        self.revert(start)
        if used not in (21000 + 32 * 16, 21000 + 32 * 40):
            raise RuntimeError(f"Anvil charges {used} gas for a transaction without code")
        return used == 21000 + 32 * 40


def attached():
    """The node stops with the test, also if the test is killed."""
    os.nice(5)
    ctypes.CDLL(None).prctl(1, signal.SIGTERM)      # PR_SET_PDEATHSIG


@contextmanager
def anvil(fork="cancun"):
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    p = subprocess.Popen([ANVIL, "--silent", "--host", "127.0.0.1", "--port", str(port), "--hardfork", fork,
                          "--timestamp", str(START), "--threads", "2", "--base-fee", "0", "--gas-price", "0",
                          "--accounts", "1", "--gas-limit", "100000000"], stdin=subprocess.DEVNULL, preexec_fn=attached)
    try:
        for _ in range(400):
            try:
                node = Node(port)
                node.rpc("eth_chainId")
                break
            except ConnectionRefusedError:
                time.sleep(0.025)
        else:
            raise TimeoutError("anvil did not start")
        yield node
    finally:
        p.terminate()
        p.wait(timeout=10)


def address(n):
    return f"0x{n:040x}"


class Pair:
    """The same world on Anvil and in the interpreter."""
    def __init__(self, node, senders):
        self.node, self.world, self.places = node, interp.World(), {}
        # What the successful calls with a claim used, and what they could have used.
        self.claims, self.claimed, self.used, self.promised = {}, 0, 0, 0
        self.senders = senders
        node.many([x for s in senders for x in (("anvil_setBalance", address(s), hex(10**24)),
                                                ("anvil_impersonateAccount", address(s)))])
        for s in senders:
            self.world.at(s).balance = 10**24
            self.world.at(s).nonce = int(node.rpc("eth_getTransactionCount", address(s), "latest"), 16)

    def send(self, sender, to, data, value=0, gas=10_000_000):
        tx = {"from": address(sender), "data": "0x"+data.hex(), "value": hex(value), "gas": hex(gas),
              "gasPrice": "0x0"}     # otherwise Anvil adds a tip
        if to is not None:
            tx["to"] = address(to)
        out = None
        if to is not None:
            out = self.node.rpc("eth_call", tx, "latest")
        h = self.node.rpc("eth_sendTransaction", tx)
        r = self.node.receipt(h)
        return out, r

    def deploy(self, sender, output, args=(), value=0):
        nonce = int(self.node.rpc("eth_getTransactionCount", address(sender), "latest"), 16)
        self.world.at(sender).nonce = nonce
        self.world.timestamp = self.clock()
        _, r = self.send(sender, None, output.creation + interp.encode(*args), value, 2**24)
        a, _ = self.world.deploy(sender, output.program, args, value)
        ok = int(r["status"], 16) == 1
        assert ok == (a != 0), f"deployment status {ok}, expected {a != 0}"
        if a:
            assert int(r["contractAddress"], 16) == a
            code = bytes.fromhex(self.node.rpc("eth_getCode", address(a), "latest")[2:])
            self.places[a] = output.places
            # What stands in the holes has to be the field there. The rest is the runtime.
            stored = self.world.at(a).storage
            for at, width, (family, field, keys) in output.holes:
                got, want = int.from_bytes(code[at:at+width], "big"), stored.get((family, keys, field), 0)
                assert got == want, f"{field}{list(keys) or ''} is {got:#x} in the code, expected {want:#x}"
                code = code[:at]+bytes(width)+code[at+width:]
            assert code == output.runtime, "installed code differs"
            self.claims[a] = {int(m["selector"], 16): m["gas"] for m in output.hints["methods"]}, output.hints["idle"]
            if output.hints.get("receive"):
                self.claims[a][0][None] = output.hints["receive"]["gas"]
            self.storage(a)
        self.world.logs.clear()
        return a, r

    def clock(self):
        """Pin the next block so TIMESTAMP agrees."""
        self.node.now += 1
        self.node.rpc("evm_setNextBlockTimestamp", hex(self.node.now))
        return self.node.now

    def limit(self, to, data):
        """The intrinsic price plus exactly the claimed gas, so a low claim runs out."""
        methods, idle = self.claims.get(to, ({}, None))
        m = methods.get(int.from_bytes(data[:4], "big") if len(data) >= 4 else 0 if data else None)
        claim = idle if m is None else None if m.get("calls") else m["max"]
        if claim is None:
            return 10_000_000
        self.claimed += 1
        return 21000 + sum(16 if x else 4 for x in data) + claim

    def call(self, sender, to, data, value=0, check=True):
        """Run on both sides and compare status, output, logs and storage."""
        self.world.timestamp = self.clock()
        claimed, limit = self.claimed, self.limit(to, data)
        tx = {"from": address(sender), "to": address(to), "data": "0x"+data.hex(),
              "value": hex(value), "gas": hex(limit), "gasPrice": "0x0"}
        # Anvil works on the parts of a batch at the same time, so the question has to be answered first.
        [out] = self.node.many([("eth_call", tx, "pending")])
        h = self.node.rpc("eth_sendTransaction", tx)
        r = self.node.receipt(h)
        self.world.logs.clear()
        ok, reply = self.world.transact(sender, to, data, value)
        got = out.data if isinstance(out, Reverted) else bytes.fromhex(out[2:])
        status = int(r["status"], 16) == 1
        assert status == ok, f"status {status}, expected {ok}"
        assert got == reply, f"output {got.hex()}, expected {reply.hex()}"
        logs = [(int(x["address"], 16), tuple(int(t, 16) for t in x["topics"]), bytes.fromhex(x["data"][2:]))
                for x in r["logs"]]
        assert logs == self.world.logs, f"logs {logs}, expected {self.world.logs}"
        if check:
            for a in self.places:
                self.storage(a)
        used = int(r["gasUsed"], 16)
        if ok and self.claimed > claimed:
            self.used, self.promised = self.used + used, self.promised + limit
        return ok, reply, used

    def storage(self, a):
        """Every logical cell of the interpreter must sit at its slot."""
        expected = {}
        for (family, keys, name), v in self.world.at(a).storage.items():
            p = self.places[a][family]
            if p.hole(name):
                continue        # `deploy` has looked, and code never changes
            f = p.field(name)
            slot = p.slot(keys, name)
            expected[slot] = expected.get(slot, 0) | v << f.shift
        if not expected:
            return
        got = self.node.many([("eth_getStorageAt", address(a), f"0x{s:064x}", "latest") for s in expected])
        for (s, v), g in zip(expected.items(), got):
            assert int(g, 16) == v, f"slot {s:#x} holds {g}, expected {v:#x}"


def calldata(signature, *args):
    return selector(signature).to_bytes(4, "big") + interp.encode(*args)
