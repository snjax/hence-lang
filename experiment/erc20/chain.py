"""Изолированный Anvil. У каждого варианта один и тот же адрес контракта и снимок сети."""
import contextlib
import http.client
import json
import os
import socket
import subprocess
import time

from scenario import Case, Model, ZERO, scenarios, signature, validation, word


class RPC:
    def __init__(self, port, *, serial=False):
        self.conn = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
        self.serial = serial

    def request(self, args):
        self.conn.request("POST", "/", json.dumps(args), {"Content-Type": "application/json"})
        return json.loads(self.conn.getresponse().read())

    def _wait_for_empty_pool(self):
        # Anvil 1.4.4 can publish a receipt before retiring the transaction
        # from its pool. A snapshot restores the nonce, but not the pool.
        # Only our single-writer, automining test node must become idle.
        deadline = time.monotonic() + 10
        while True:
            status = self.call("txpool_status")
            if int(status["pending"], 16) == int(status["queued"], 16) == 0:
                return
            if time.monotonic() >= deadline:
                raise TimeoutError(f"Anvil transaction pool before evm_revert: {status}")
            time.sleep(0.001)

    def call(self, method, *params):
        if self.serial and method == "evm_revert":
            self._wait_for_empty_pool()
        res = self.request(dict(id=1, jsonrpc="2.0", method=method, params=params))
        if "error" in res:
            raise RuntimeError((method, res["error"]))
        return res["result"]

    def query(self, tx):
        res = self.request(dict(id=1, jsonrpc="2.0", method="eth_call", params=[tx, "latest"]))
        if "result" in res:
            return True, res["result"]
        err = res["error"]
        if err["code"] != 3 or "data" not in err:
            raise RuntimeError(err)
        return False, err["data"]

    def check(self, queries, label):
        payload = [dict(id=i, jsonrpc="2.0", method=q[0], params=q[1]) for i, q in enumerate(queries)]
        replies = sorted(self.request(payload), key=lambda reply: reply["id"])
        assert len(replies) == len(queries)
        for i, (query, reply) in enumerate(zip(queries, replies)):
            assert reply["id"] == i and reply.get("result") == query[2], (label, query, reply)

    def send(self, tx):
        # On the private node each send waits for its receipt. After evm_revert
        # Anvil 1.4.4 can still pick the discarded transaction's next nonce.
        # Read the restored account directly, including after resets/setNonce.
        if self.serial and "nonce" not in tx and "from" in tx:
            tx = dict(tx, nonce=self.call("eth_getTransactionCount", tx["from"], "latest"))
        digest = self.call("eth_sendTransaction", tx)
        for _ in range(1000):
            receipt = self.call("eth_getTransactionReceipt", digest)
            if receipt:
                return receipt
            time.sleep(0.01)
        raise TimeoutError(digest)

    def keccak(self, data):
        return self.call("web3_sha3", "0x" + data.hex())


@contextlib.contextmanager
def anvil(*flags):
    with socket.socket() as available:
        available.bind(("127.0.0.1", 0))
        port = available.getsockname()[1]
    args = ["anvil", "--silent", "--host", "127.0.0.1", "--port", str(port),
            "--hardfork", "cancun", "--threads", "2", *flags]
    with subprocess.Popen(args, env={**os.environ, "RAYON_NUM_THREADS": "2"}) as process:
        rpc = RPC(port, serial=True)
        try:
            for _ in range(1000):
                if process.poll() is not None:
                    raise RuntimeError("Anvil завершился при запуске")
                try:
                    assert int(rpc.call("eth_chainId"), 16) == 31337
                    break
                except ConnectionRefusedError:
                    rpc.conn.close()
                    time.sleep(0.03)
            else:
                raise TimeoutError("Anvil")
            yield rpc
        finally:
            rpc.conn.close()
            process.terminate()


def logs(receipt):
    return [{k: log[k] for k in ("address", "data", "topics")} for log in receipt["logs"]]


def slots(rpc, model):
    def key(a, b):
        return rpc.keccak(bytes.fromhex(word(a) + word(b)))
    balances = {a: key(a, 0) for a in model.balances}
    roots = {a: key(a, 1) for a in model.balances}
    approvals = {(a, b): key(b, roots[a]) for a, b in model.allowances}
    return balances, approvals


def check_state(rpc, model, selectors, keys, label):
    queries = []

    def view(method, args, expected):
        payload = Case("", ZERO, method, args).encode(selectors)
        queries.append(("eth_call", [{"to": model.contract, "data": payload}, "latest"], "0x" + word(expected)))

    def storage(key, n):
        queries.append(("eth_getStorageAt", [model.contract, key, "latest"], "0x" + word(n)))

    view("totalSupply", (), model.supply)
    for a, n in model.balances.items():
        view("balanceOf", (a,), n)
        storage(keys[0][a], n)
    for pair, n in model.allowances.items():
        view("allowance", pair, n)
        storage(keys[1][pair], n)
    rpc.check(queries, label)


def measure(rpc, token, cfg, check_every_state=True, validation_only=False):
    snapshot = rpc.call("evm_snapshot")
    try:
        accounts = rpc.call("eth_accounts")[:3]
        receipt = rpc.send({"from": accounts[0], "data": token["creation"], "gas": hex(8_000_000)})
        contract = receipt["contractAddress"]
        assert receipt["status"] == "0x1"
        assert rpc.call("eth_getCode", contract, "latest") == token["runtime"]
        hashes = {e["name"]: rpc.keccak(signature(e).encode())
                  for e in token["abi"] if e["type"] in ("event", "error")}
        selectors = {k.split("(")[0]: v for k, v in token["selectors"].items()}
        model = Model(cfg, accounts, contract, hashes)
        assert logs(receipt) == [model.event("Transfer", ZERO, accounts[0], model.supply)]
        keys = slots(rpc, model)
        check_state(rpc, model, selectors, keys, "constructor")
        steps, states, gas = [], [model.snapshot()], {}
        cases = (validation(accounts, model.supply, token["abi"], selectors) if validation_only
                 else scenarios(accounts, model.supply))
        for case in cases:
            tx = {"from": case.sender, "to": contract, "data": case.encode(selectors),
                  "gas": hex(1_000_000), "value": hex(case.value)}
            expected = model.step(case)
            success, data = rpc.query(tx)
            assert expected[:2] == (success, data), (case.label, expected, success, data)
            if case.sender != ZERO:
                result = rpc.send(tx)
                assert int(result["status"], 16) == int(success), (case.label, result)
                assert logs(result) == expected[2], (case.label, result, expected)
                gas[case.label] = int(result["gasUsed"], 16)
            else:
                assert not success
            before = len(states) - 1
            after = model.snapshot()
            if states[before] != after:
                assert success
                states.append(after)
            if check_every_state:
                check_state(rpc, model, selectors, keys, case.label)
            steps.append(dict(label=case.label, sender=case.sender, calldata=tx["data"],
                              value=tx["value"], success=success, returndata=data,
                              logs=expected[2], before=before, after=len(states) - 1))
        if not check_every_state:
            check_state(rpc, model, selectors, keys, "final")
        return {"contract": contract, "accounts": accounts, "states": states, "steps": steps,
                "deployment": {"logs": logs(receipt), "gas": int(receipt["gasUsed"], 16)},
                "gas": gas}
    finally:
        assert rpc.call("evm_revert", snapshot)


def fixtures(rpc, result):
    cases = []
    for tx in result["steps"]:
        if tx["label"] not in ("transfer.new", "transfer.self", "transfer.insufficient"):
            continue
        addresses = sorted({tx["sender"], "0x" + tx["calldata"][34:74]})
        keys = {a: rpc.keccak(bytes.fromhex(word(a) + word(0))) for a in addresses}

        def balances(index):
            state = result["states"][index]
            return {k: "0x" + word(int(state["balances"][a])) for a, k in keys.items()}

        cases.append({
            "address": result["contract"], "sender": tx["sender"],
            "slots": balances(tx["before"]), "calldata": tx["calldata"],
            "returndata": tx["returndata"], "success": tx["success"],
            "afterSlots": balances(tx["after"]),
            "logs": [dict(topics=log["topics"], data=log["data"]) for log in tx["logs"]]
        })
    assert len(cases) == 3
    return cases
