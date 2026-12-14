#!/usr/bin/env python3
"""Rebuild and measure the V1 Exchange against the official creation bytecode."""
from contextlib import contextmanager
from hashlib import sha256
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import socket
import subprocess
import time

from build import render

ROOT = Path(__file__).resolve().parent
SOLC = os.environ.get("SOLC", str(Path.home() / ".svm" / "0.8.34" / "solc-0.8.34"))
BASE = "https://github.com/Uniswap/v1-contracts/tree/c10c08d81d6114f694baa8bd32f555a40f6264da"
UPSTREAM = {
    "exchange.txt": "2fe3e203b0dffba65212270ed0460962bde22799999ff42c1cc1bb6dccef07f5",
    "uniswap_exchange.json": "e8b5a58f5b24d3ddb9888454e1fa05f8d0f38f421862248f979937677b68a9e9",
    "uniswap_exchange.vy": "0ec61e17c9d46d178c97443ee5c18d04eb7a8cac84179ad664b14da52d333a8f",
}
ETH = 10**18
MAX = 2**256-1
DEADLINE = 2_000_000_000
ZERO = "0x" + "00"*20
GAS = hex(10_000_000)


def digest(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def code_info(obj):
    raw = bytes.fromhex(obj[2:])
    return {"bytes": len(raw), "sha256": sha256(raw).hexdigest()}


def compile_code(source, language, runs, content=None):
    spec = {"language": language, "sources": {source: {"content": content if content is not None else (ROOT/source).read_text()}},
            "settings": {"optimizer": {"enabled": True, "runs": runs}, "evmVersion": "cancun",
                         "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object"]}}}}
    raw = subprocess.check_output([SOLC, "--standard-json"], input=json.dumps(spec), text=True)
    result = json.loads(raw)
    for err in result.get("errors", []):
        if err["severity"] == "error":
            raise RuntimeError(err["formattedMessage"])
    return {k: ("0x"+v["evm"]["bytecode"]["object"], "0x"+v["evm"]["deployedBytecode"]["object"])
            for k, v in result["contracts"][source].items()}


class RPC:
    def __init__(self, port):
        self.client = HTTPConnection("127.0.0.1", port, timeout=20)

    def batch(self, requests, permit_revert=False):
        payload = [{"jsonrpc": "2.0", "id": i, "method": method, "params": params}
                   for i, (method, params) in enumerate(requests)]
        self.client.request("POST", "/", json.dumps(payload), {"Content-Type": "application/json"})
        resp = self.client.getresponse()
        assert resp.status == 200, resp.status
        rows = sorted(json.loads(resp.read()), key=lambda row: row["id"])
        assert [r["id"] for r in rows] == list(range(len(payload)))
        out = []
        for r in rows:
            if "error" not in r:
                out.append(r["result"])
            elif permit_revert and r["error"]["code"] == 3:
                out.append({"revert": r["error"]["data"]})
            else:
                raise RuntimeError((payload[r["id"]], r["error"]))
        return out

    def __call__(self, method, *args):
        return self.batch([(method, list(args))])[0]

    def send(self, tx):
        txid = self("eth_sendTransaction", tx)
        for _ in range(100):
            receipt = self("eth_getTransactionReceipt", txid)
            if receipt is not None:
                break
            time.sleep(0.002)
        assert receipt and receipt["transactionHash"] == txid
        return receipt


@contextmanager
def local_node():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    with subprocess.Popen(["anvil", "--quiet", "--host", "127.0.0.1", "--port", str(port),
                           "--hardfork", "cancun", "--threads", "2", "--timestamp", "1800000000",
                           "--base-fee", "0", "--gas-price", "0", "--disable-min-priority-fee"]) as node:
        rpc = RPC(port)
        try:
            for _ in range(100):
                if node.poll() is not None:
                    raise RuntimeError("Anvil exited")
                try:
                    assert rpc("eth_chainId") == "0x7a69"
                    break
                except ConnectionRefusedError:
                    rpc.client.close()
                    time.sleep(0.03)
            else:
                raise RuntimeError("Anvil did not start")
            rpc('anvil_setBlockTimestampInterval', 1)
            yield rpc
        finally:
            rpc.client.close()
            node.terminate()


def word(n):
    return f"{int(n, 16) if isinstance(n, str) else n:064x}"


def signatures(rpc):
    abi = json.loads((ROOT / "upstream/uniswap_exchange.json").read_text())
    sigs = {x["name"]: x["name"] + "(" + ",".join(p["type"] for p in x["inputs"]) + ")"
            for x in abi if x["name"] != "__default__"}
    sigs["register"] = "register(address,address)"
    hashes = rpc.batch([("web3_sha3", ["0x"+sig.encode().hex()]) for sig in sigs.values()])
    return {k: v[:10] for k, v in zip(sigs, hashes)}


def observable_call(frame):
    # Gas and forwarded gas differ across builds. Calls, values, ABI and errors must agree.
    head = {k: v for k, v in frame.items() if k not in ("gas", "gasUsed", "calls")}
    return {**head, "calls": [observable_call(child) for child in frame.get("calls", [])]}


class Scenario:
    def __init__(self, rpc, fixtures, selector):
        self.rpc, self.sigs = rpc, selector
        self.alice, self.bob, self.carol = rpc("eth_accounts")[:3]
        self.registry, self.t1, self.t2 = [self.deploy(fixtures[k][0])[0] for k in ("Registry", "Token", "Token")]
        self.gas = {}
        self.trace = []
        self.calls = []

    def data(self, name, *args):
        return self.sigs.get(name, name) + "".join(map(word, args))

    def tx(self, to, data, value=0, sender=None):
        tx = {"from": sender or self.alice, "data": data, "value": hex(value), "gas": GAS, "gasPrice": "0x0"}
        if to is not None:
            tx["to"] = to
        return tx

    def deploy(self, code):
        receipt = self.rpc.send(self.tx(None, code))
        assert receipt["status"] == "0x1", receipt
        return receipt["contractAddress"], int(receipt["gasUsed"], 16)

    def prepare_checks(self):
        users = [self.alice, self.bob, self.carol, ZERO, self.a, self.b]
        self.checks = [("eth_getBalance", [address, "latest"]) for address in users]
        self.checks.extend(("eth_getProof", [address, [], "latest"]) for address in (self.a, self.b, self.t1, self.t2, self.registry))
        for pool, token in ((self.a, self.t1), (self.b, self.t2)):
            for addr in users:
                for asset in (pool, token):
                    self.checks.append(("eth_call", [self.tx(asset, self.data("balanceOf", addr)), "latest"]))
            for method in ("tokenAddress", "factoryAddress", "name", "symbol", "decimals", "totalSupply"):
                self.checks.append(("eth_call", [self.tx(pool, self.data(method)), "latest"]))
            for asset, spender in ((pool, self.bob), (token, pool)):
                self.checks.append(("eth_call", [self.tx(asset, self.data("allowance", self.alice, spender)), "latest"]))

    def state(self):
        state = self.rpc.batch(self.checks)
        # Compare the whole storage trie independently of codeHash.
        return [v["storageHash"] if isinstance(v, dict) else v for v in state]

    def act(self, tag, name, *args, value=0, target=None, sender=None, ok=True, measure=True):
        tx = self.tx(target or self.a, self.data(name, *args), value, sender)
        out = self.rpc.batch([("eth_call", [tx, "latest"])], permit_revert=True)[0]
        receipt = self.rpc.send(tx)
        assert (receipt["status"] == "0x1") == ok and isinstance(out, str) == ok, (tag, out, receipt)
        assert int(receipt["effectiveGasPrice"], 16) == 0
        frame = self.rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        actual = frame.get("output", "0x")
        assert actual == (out if ok else out["revert"]), (tag, actual, out)
        self.calls.append((tag, observable_call(frame)))
        logs = [[log["address"], log["topics"], log["data"]] for log in receipt["logs"]]
        state = self.state()
        self.trace.append({"tag": tag, "tx": tx, "return": out, "status": receipt["status"], "logs": logs, "state": state})
        if measure:
            assert ok and tag not in self.gas
            self.gas[tag] = int(receipt["gasUsed"], 16)
        return out

    def views(self, tag):
        names = ("getEthToTokenInputPrice", "getEthToTokenOutputPrice", "getTokenToEthInputPrice", "getTokenToEthOutputPrice")
        values = (0, 1, 997, 10**9, ETH, 100*ETH, MAX//1000, MAX)
        checks = [("eth_call", [self.tx(self.a, self.data(k, v)), "latest"]) for k in names for v in values]
        answers = self.rpc.batch(checks, permit_revert=True)
        if tag != "empty":
            for i in range(0, len(answers), len(values)):
                assert isinstance(answers[i], dict) and isinstance(answers[i+4], str)
        self.trace.append({"tag": "views_"+tag, "views": answers})

    def fixture(self):
        rpc, who, token, pool = self.rpc, self.alice, self.t1, self.a

        def slot(first, second):
            return int(rpc("web3_sha3", "0x" + word(first) + word(second)), 16)

        def storage(address, keys):
            return {str(k): rpc("eth_getStorageAt", address, hex(k), "latest") for k in keys}

        # Solidity orders the mapping key first. This Vyper version orders the root first.
        reserve_slot = slot(pool, 0)
        token_slots = storage(token, [reserve_slot, slot(who, 0), slot(pool, slot(who, 1))])
        token_balance = int(token_slots[str(reserve_slot)], 16)
        balance = int(rpc("eth_getBalance", pool, "latest"), 16)
        amount = ETH
        quotes = []
        for method in ("getTokenToEthInputPrice", "getTokenToEthOutputPrice", "getEthToTokenInputPrice", "getEthToTokenOutputPrice"):
            data = self.data(method, amount)
            out = rpc("eth_call", self.tx(pool, data), "latest")
            x, y = (token_balance, balance) if method.startswith("getToken") else (balance, token_balance)
            expected = (997*amount*y // (1000*x + 997*amount) if "Input" in method else
                        (1000*x*amount) // (997*(y-amount)) + 1)
            assert int(out, 16) == expected, (method, out, expected)
            quotes.append({"method": method, "amount": amount, "calldata": data, "returndata": out})
        return {"address": pool, "sender": who, "value": 0, "balance": balance, "tokenBalance": token_balance,
                "timestamp": int(rpc("eth_getBlockByNumber", "latest", False)["timestamp"], 16),
                "slots": storage(pool, list(range(8)) + [slot(4, who)]),
                "token": {"address": token, "code": rpc("eth_getCode", token, "latest"), "slots": token_slots},
                "quotes": quotes, **quotes[0]}

    def run(self, creation, seed):
        a, gas = self.deploy(creation)
        b, gas2 = self.deploy(creation)
        assert gas == gas2
        self.a, self.b = a, b
        runtime = self.rpc("eth_getCode", a, "latest")
        assert runtime == self.rpc("eth_getCode", b, "latest")
        self.prepare_checks()
        self.trace.append({"tag": "deployed", "state": self.state()})
        f, d, dst = self.act, DEADLINE, self.carol
        for number, (pool, token) in enumerate(((a, self.t1), (b, self.t2))):
            f("setup"+str(number), "register", token, pool, target=self.registry, measure=False)
            f("approveToken"+str(number), "approve", pool, MAX, target=token, measure=False)
        self.views("empty")
        x, y = (100*ETH, 100000*ETH) if seed == 0 else (137*ETH + seed, 99800*ETH)
        f("firstDeposit", "addLiquidity", 0, y, d, value=x)
        f("secondPool", "addLiquidity", 0, 3*y, d, value=2*x, target=b, measure=False)
        self.views("full")
        self.example = self.fixture()
        if seed:
            # Exact multiple: this is floor+1, even when ceil would be one less.
            q = self.tx(self.a, self.data("getEthToTokenOutputPrice", 99700*ETH))
            answer = self.rpc("eth_call", q, "latest")
            assert int(answer, 16) == x * 1000 + 1
            self.trace.append({"tag": "exact_multiple", "tx": q, "return": answer})
        f("addLiquidity", "addLiquidity", 1, y, d, value=ETH + seed)
        f("removeLiquidity", "removeLiquidity", ETH//2, 1, 1, d)
        f("transfer", "transfer", self.bob, ETH)
        f("approve", "approve", self.bob, 2*ETH)
        f("transferFrom", "transferFrom", self.alice, dst, ETH, sender=self.bob)
        f("lpSelf", "transfer", self.alice, ETH, measure=False)
        f("lpZero", "transfer", self.bob, 0, measure=False)
        f("fallback", "0x", value=ETH//100 + seed)
        for mode in ("Swap", "Transfer"):
            to = (dst,) if mode == "Transfer" else ()
            for kind in ("Input", "Output"):
                exact_in = kind == "Input"
                key = "ethToToken" + mode + kind
                f(key, key, 1 if exact_in else 9*ETH, d, *to, value=ETH//10 + seed)
                key = "tokenToEth" + mode + kind
                f(key, key, 40*ETH + seed if exact_in else ETH//100, 1 if exact_in else 1000*ETH, d, *to)
                for route, dest in (("Token", self.t2), ("Exchange", b)):
                    key = "tokenTo" + route + mode + kind
                    f(key, key, 20*ETH + seed, 1 if exact_in else 1000*ETH, 1 if exact_in else ETH, d, *to, dest)
        self.views("traded")
        negatives = [
            ("initialized", "setup", [self.t1], 0),
            ("expired", "addLiquidity", [1, y, 1], ETH),
            ("maxTokens", "addLiquidity", [1, 1, d], ETH),
            ("lowLP", "removeLiquidity", [1000*ETH, 1, 1, d], 0),
            ("slippage", "ethToTokenSwapInput", [MAX, d], ETH),
            ("zeroRecipient", "ethToTokenTransferInput", [1, d, ZERO], ETH),
            ("excessOutput", "tokenToEthSwapOutput", [200*ETH, MAX, d], 0),
            ("overflow", "tokenToEthSwapInput", [MAX, 1, d], 0),
            ("missingPool", "tokenToTokenSwapInput", [ETH, 1, 1, d, ZERO], 0),
            ("selfRoute", "tokenToExchangeSwapInput", [ETH, 1, 1, d, a], 0),
            ("lpBalance", "transfer", [self.bob, MAX], 0),
            ("lpAllowance", "transferFrom", [self.alice, dst, ETH], 0),
            ("nonpayable", "totalSupply", [], 1),
        ]
        for tag, method, args, value in negatives:
            f(tag, method, *args, value=value, ok=False, measure=False)
        self.runtime, self.deploy_gas = runtime, gas
        assert len(self.gas) == 23
        return self


def verify(left, right):
    assert len(left.trace) == len(right.trace)
    for a, b in zip(left.trace, right.trace):
        if a != b:
            raise AssertionError((a["tag"], [(k, a[k], b[k]) for k in a if a[k] != b[k]]))
    assert left.example == right.example
    assert len(left.calls) == len(right.calls)
    for a, b in zip(left.calls, right.calls):
        assert a == b, (a, b)


def trial(rpc, fixtures, selectors, bytecode, seed):
    point = rpc("evm_snapshot")
    try:
        return Scenario(rpc, fixtures, selectors).run(bytecode, seed)
    finally:
        if not rpc("evm_revert", point):
            raise RuntimeError("Failed to reset local Anvil state")


def gas_rows(reference, winner):
    return {k: {"original": before, "candidate": winner.gas[k], "saved": before-winner.gas[k]}
            for k, before in reference.gas.items()}


def measure(rpc):
    for name, expected in UPSTREAM.items():
        if sha256((ROOT/"upstream"/name).read_bytes()).hexdigest() != expected:
            raise ValueError("Modified reference file: " + name)
    creation = (ROOT/"upstream/exchange.txt").read_text().strip()
    fixtures = compile_code("Fixture.sol", "Solidity", 200)
    selectors = signatures(rpc)
    original = trial(rpc, fixtures, selectors, creation, 0)
    print("original", len(original.runtime[2:])//2, sum(original.gas.values()), flush=True)
    rounds, best, missed = [], None, 0
    for depth in range(6):
        source, origin = render(depth, selectors)
        init, runtime = compile_code("Exchange.yul", "Yul", 200, source)["Exchange"]
        current = trial(rpc, fixtures, selectors, init, 0)
        verify(original, current)
        assert runtime == current.runtime
        score = (sum(current.gas.values()), code_info(runtime)["bytes"])
        print(f"depth={depth}", score[1], score[0], flush=True)
        rounds.append({"depth": depth, "runtime": code_info(runtime), "deploy_gas": current.deploy_gas,
                       "gas_sum": score[0], "gas": current.gas, "trace_sha256": digest(current.trace)})
        if best is None or score < best[0]:
            best = score, depth, current, init, source
            missed = 0
        else:
            missed += 1
        if missed == 2:
            break
    _, depth, winner, init, source = best
    print("winner", depth, flush=True)
    alt_original = trial(rpc, fixtures, selectors, creation, 12345789)
    alt_winner = trial(rpc, fixtures, selectors, init, 12345789)
    verify(alt_original, alt_winner)
    assert winner.runtime == alt_winner.runtime
    report = {
        "upstream": {"commit_url": BASE, "sha256": UPSTREAM},
        "anvil": rpc("web3_clientVersion"), "hardfork": "cancun",
        "compiler": subprocess.check_output([SOLC, "--version"], text=True).splitlines()[-1],
        "optimizer_runs": 200, "price_source": origin,
        "original": {"runtime": code_info(original.runtime), "creation": code_info(creation),
                     "deploy_gas": original.deploy_gas, "gas_sum": sum(original.gas.values())},
        "candidate": {"runtime": code_info(winner.runtime), "creation": code_info(init),
                      "deploy_gas": winner.deploy_gas, "gas_sum": sum(winner.gas.values()), "depth": depth},
        "gas": gas_rows(original, winner), "rounds": rounds,
        "trace_sha256": digest(original.trace), "trace_steps": len(original.trace),
        "holdout": {"seed": 12345789, "trace_sha256": digest(alt_original.trace),
                    "trace_steps": len(alt_original.trace), "gas": gas_rows(alt_original, alt_winner)},
    }
    assert report["trace_sha256"] == digest(winner.trace)
    return {"Exchange.yul": source, "runtime.hex": winner.runtime+"\n", "creation.hex": init+"\n",
            "original.hex": original.runtime+"\n", "fixture.json": json.dumps(winner.example, indent=2)+"\n",
            "results.json": json.dumps(report, indent=2)+"\n"}


if __name__ == "__main__":
    import argparse
    if not __debug__:
        raise SystemExit("Python assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="reproduce the recorded artifacts without overwriting them")
    args = parser.parse_args()
    with local_node() as client:
        artifacts = measure(client)
    for name, value in artifacts.items():
        if args.check:
            if (ROOT/name).read_text() != value:
                raise RuntimeError("Artifact mismatch: " + name)
        else:
            (ROOT/name).write_text(value)
    print("verified", ", ".join(artifacts))
