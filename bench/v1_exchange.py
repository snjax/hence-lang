"""Differential Cancun receipts for the 16-method Exchange and pinned Uniswap V1."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

from exchange_price import quote
from inventory import raw
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word
from v1_lp import EXCHANGE, METADATA, STATES, WRITES, Ledger, address, calldata, operation_list, storage_keys

OUT = Path(__file__).resolve().parent / "results/v1-exchange"
QUOTES = ("getEthToTokenInputPrice", "getEthToTokenOutputPrice",
          "getTokenToEthInputPrice", "getTokenToEthOutputPrice")
VIEWS = ("name", "symbol", "decimals", "totalSupply", "tokenAddress", "factoryAddress")
REVERT = (False, "0x")
SUPPLY = 10**24


def artifacts(rpc):
    upstream = EXCHANGE / "upstream"
    pinned = json.loads((EXCHANGE / "results.json").read_text())["upstream"]
    for name, digest in pinned["sha256"].items():
        assert hashlib.sha256((upstream / name).read_bytes()).hexdigest() == digest, name
    abi = json.loads((upstream / "uniswap_exchange.json").read_text())
    selectors = {}
    with (OUT.parent / "history/abi-current.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["contract"] != "ExchangeSpec":
                continue
            signature = row["signature"]
            name = signature.split("(")[0]
            entry, = [x for x in abi if x.get("name") == name and x["type"] == row["kind"]]
            assert signature == name + "(" + ",".join(x["type"] for x in entry["inputs"]) + ")"
            digest = rpc.keccak(signature.encode())
            if entry["type"] == "function":
                assert not entry["payable"]
                assert row["outputs"] == (",".join(x["type"] for x in entry["outputs"]) or "-")
                assert row["mutability"] == ("view" if entry["constant"] else "nonpayable")
                digest = digest[:10]
            else:
                assert entry["type"] == "event" and not entry["anonymous"]
                assert row["indexed"] == "110" == "".join(str(int(x["indexed"])) for x in entry["inputs"])
            assert row["selector_or_topic"] == digest and name not in selectors
            selectors[name] = digest
    assert set(selectors) == set(VIEWS) | WRITES | set(QUOTES) | {
        "Transfer", "Approval", "balanceOf", "allowance", "setup"}
    assert len(set(selectors.values())) == len(selectors) == 18
    images = {"v1": (hexfile(upstream / "exchange.txt"), hexfile(EXCHANGE / "original.hex"))}
    for label in ("exchange", "token"):
        images[label] = tuple(hexfile(toolchain.ROOT / f"backend/{label}.{stage}.hex")
                              for stage in ("creation", "runtime"))
    info = {label: {stage: {"sha256": hashlib.sha256(b).hexdigest(), "bytes": len(b)}
                    for stage, b in zip(("creation", "runtime"), pair, strict=True)}
            for label, pair in images.items()}
    return images, {"upstream": pinned, "selectors": selectors, "images": info}


def event(addr, topic, src, dst, n):
    return {"address": addr, "topics": [topic, raw(src), raw(dst)], "data": raw(n)}


def deploy(rpc, creator, images, label, info):
    init, rt = images[label]
    tx = {"from": creator, "data": "0x"+init.hex(), "gas": hex(5_000_000)}
    assert rpc.query(tx) == (True, "0x"+rt.hex())
    receipt = rpc.send(tx)
    addr = receipt["contractAddress"]
    assert receipt["status"] == "0x1" and rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
    logs = [event(addr, info["selectors"]["Transfer"], 0, int(creator, 16), SUPPLY)] if label == "token" else []
    assert chain.logs(receipt) == logs
    info["images"][label].update(address=addr, deployGas=int(receipt["gasUsed"], 16))
    return addr


def static_trace(rpc, tx, helper):
    # Give the normal sender a temporary STATICCALL wrapper for this read-only trace.
    code = "0x365f5f375f5f365f73" + tx["to"][2:] + "620f4240fa5000"
    wrapper = dict(tx, to=tx["from"], gas=hex(1_500_000))
    wrapper["from"] = helper
    trace = rpc.call("debug_traceCall", wrapper, "latest",
                     {"tracer": "callTracer", "stateOverrides": {tx["from"]: {"code": code}}})
    child, = trace["calls"]
    assert child["type"] == "STATICCALL" and child["to"] == tx["to"]
    assert child["from"] == tx["from"] and child["input"] == tx["data"]
    return child


class Trial:
    def __init__(self, rpc, label, pool, token, users, selectors):
        self.rpc, self.rebuilt = rpc, label == "exchange"
        self.pool, self.token, self.s = pool, token, selectors
        self.ids = {k: int(v, 16) for k, v in zip(("alice", "bob", "carol"), users[:3], strict=True)}
        self.ids.update(zero=0, pool=int(pool, 16))
        self.helper, self.rows = users[3], []
        self.creator, self.asset = 0, 0
        self.eth, self.tokens = 0, 0
        self.real = True
        self.install("empty")

    def install(self, fixture):
        self.ledger = Ledger(STATES[fixture], self.ids)
        self.keys = storage_keys(self.rpc, self.rebuilt, self.ledger)
        # Use real setup metadata. Only the LP ledger needs synthetic funding.
        if fixture != "empty":
            for name, args, n in self.ledger.reads():
                if name not in METADATA:
                    self.rpc.call("anvil_setStorageAt", self.pool, raw(self.keys[name, args]), raw(n))
        self.keys["tokenAddress", ()] = 0 if self.rebuilt else 6
        self.keys["factoryAddress", ()] = (3 << 159) if self.rebuilt else 7
        assert len(set(self.keys.values())) == len(self.keys)
        self.verify(fixture)

    def verify(self, case):
        reads = [("eth_getBalance", [self.pool, "latest"], hex(self.eth))]
        for name, args, n in [*self.ledger.reads(), ("factoryAddress", (), self.creator),
                              ("tokenAddress", (), self.asset)]:
            expected = raw(0 if name in METADATA and not self.asset else n)
            tx = {"to": self.pool, "data": calldata(self.s, name, args)}
            reads.append(("eth_call", [tx, "latest"], expected))
            if (name, args) in self.keys:
                reads.append(("eth_getStorageAt", [self.pool, raw(self.keys[name, args]), "latest"], expected))
        if self.real:
            for owner, n in [(self.ids["alice"], SUPPLY - self.tokens), (self.ids["pool"], self.tokens)]:
                tx = {"to": self.token, "data": calldata(self.s, "balanceOf", (owner,))}
                reads.append(("eth_call", [tx, "latest"], raw(n)))
        self.rpc.check(reads, case)

    def call(self, phase, name, case, sender, args, expected, *, logs=(), writes=False,
             child=None, extra="", value=0):
        data = calldata(self.s, name, args) + extra
        tx = {"from": address(sender), "to": self.pool, "data": data, "value": hex(value), "gas": hex(300_000)}
        ok, output = expected
        error = None if ok else "execution reverted"

        def nested(trace):
            if child is None:
                assert not trace.get("calls"), trace
                return
            target, reason, reply = child
            sub, = trace["calls"]
            assert (sub["from"], sub["to"], sub["type"], sub["input"]) == (
                self.pool, address(target), "STATICCALL", calldata(self.s, "balanceOf", (self.ids["pool"],)))
            assert sub.get("error") == reason and sub.get("output", "0x") == reply and not sub.get("calls"), sub

        static = "n/a"
        if value == 0:
            probe = static_trace(self.rpc, tx, self.helper)
            assert probe.get("error") == ("StateChangeDuringStaticCall" if writes else error), (case, probe)
            assert probe.get("output", "0x") == ("0x" if writes else output), probe
            nested(probe)
            static = "violation" if writes else "ok" if ok else "revert"
        observed = self.rpc.query(tx)
        assert observed == expected, (phase, name, case, expected, observed)
        receipt = self.rpc.send(tx)
        assert receipt["status"] == hex(int(ok)) and chain.logs(receipt) == list(logs), receipt
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == output and trace.get("error") == error, trace
        nested(trace)
        self.verify(f"{phase}.{name}.{case}")
        result = str(int(output, 16)) if output != "0x" else "ok" if ok else "revert"
        self.rows.append((phase, name, case, result, static, len(logs), int(child is not None),
                          int(receipt["gasUsed"], 16)))

    def lp(self, phase, name, case, sender, args):
        owner = args[0] if name == "transferFrom" else sender
        writes = name == "approve" or (name in WRITES and self.ledger.bal[owner] >= args[-1])
        expected, logs = self.ledger.step(self.s, name, sender, args)
        for log in logs:
            log["address"] = self.pool
        self.call(phase, name, case, sender, args, expected, logs=logs, writes=writes)

    def reserve(self, eth, tokens):
        self.eth = eth
        self.rpc.call("anvil_setBalance", self.pool, hex(eth))
        amount = tokens - self.tokens
        assert amount >= 0
        if amount:
            tx = {"from": address(self.ids["alice"]), "to": self.token, "gas": hex(120_000),
                  "data": calldata(self.s, "transfer", (self.ids["pool"], amount))}
            assert self.rpc.query(tx) == (True, raw(1))
            receipt = self.rpc.send(tx)
            assert receipt["status"] == "0x1" and chain.logs(receipt) == [
                event(self.token, self.s["Transfer"], self.ids["alice"], self.ids["pool"], amount)]
            self.tokens = tokens
        self.verify("reserve")

    def prices(self, phase, case, n, *, reply=None, extra=""):
        for name in QUOTES:
            child = None
            result = None
            if n:
                reason, data = (None, raw(self.tokens)) if reply is None else reply
                if self.asset == 0:
                    data = "0x"
                if self.asset != 0 or self.rebuilt:
                    child = self.asset, reason, data
                if reason is None and (len(data) >= 66 or (case == "31-bytes" and not self.rebuilt)):
                    tokens = int(data[:66].ljust(66, "0"), 16)
                    x, y = (self.eth, tokens) if "EthToToken" in name else (tokens, self.eth)
                    result = quote("Output" in name, x, y, n)
            expected = REVERT if result is None else (True, raw(result))
            self.call(phase, name, case, self.ids["carol"], (n,), expected, child=child, extra=extra)

    def probes(self):
        a, b = self.ids["alice"], self.ids["bob"]
        examples = {"transfer": (b, 1), "transferFrom": (a, b, 1), "approve": (b, 1),
                    "balanceOf": (a,), "allowance": (a, b), "setup": (int(self.token, 16),)}
        rows = {}
        for name, args in examples.items():
            for kind, params in [("short", args[:-1]), ("dirty", (1 << 160 | args[0], *args[1:]))]:
                tx = {"to": self.pool, "from": address(a), "data": calldata(self.s, name, params)}
                result = self.rpc.query(tx)
                if self.rebuilt or kind == "dirty" or name == "setup":
                    assert result == REVERT, (kind, name, result)
                else:
                    assert result == (True, raw(int(name in WRITES))), (kind, name, result)
                rows[f"{name}.{kind}"] = result
        return rows

    def run(self):
        a, b, c = (self.ids[k] for k in ("alice", "bob", "carol"))
        asset = int(self.token, 16)
        probes = self.probes()
        for name in VIEWS:
            self.call("fresh", name, "before-setup", a, (), (True, raw(0)))
        self.prices("fresh", "before-setup", 10)
        self.lp("fresh", "approve", "before-setup", a, (b, 7))
        self.lp("fresh", "transfer", "no-funds", a, (b, 1))
        self.lp("fresh", "transferFrom", "zero", b, (a, b, 0))
        self.call("setup", "setup", "zero", b, (0,), REVERT)
        self.call("setup", "setup", "dirty", b, (asset | 1 << 160,), REVERT)
        self.call("setup", "setup", "with-eth", b, (asset,), REVERT, value=1)
        self.creator, self.asset = b, asset
        self.call("setup", "setup", "first", b, (asset,), (True, "0x"), writes=True)
        self.call("setup", "setup", "repeat", b, (asset,), REVERT)
        self.call("setup", "setup", "replace", c, (a,), REVERT)
        after = {**METADATA, "tokenAddress": asset, "factoryAddress": b, "totalSupply": 0}
        for name in VIEWS:
            self.call("setup", name, "after-setup", a, (), (True, raw(after[name])))
        self.lp("setup", "allowance", "preserved", c, (a, b))
        self.prices("live", "empty", 1)
        self.reserve(1000, 0)
        self.prices("live", "no-token", 1)
        self.reserve(0, 997)
        self.prices("live", "no-eth", 1)
        self.reserve(1000, 997)
        for case, n in [("zero", 0), ("one", 1), ("small", 17), ("all-token", 997),
                        ("all-eth", 1000), ("above", 1001), ("max", MAX)]:
            self.prices("live", case, n)
        self.prices("live", "trailing", 17, extra="f00d")
        for name in QUOTES:
            self.call("live", name, "with-eth", c, (1,), REVERT, value=1)
            self.call("live", name, "short", c, (), REVERT)
        self.reserve(10**18, 3*10**20)
        self.prices("live", "asymmetric", 10**15)
        self.prices("live", "product-overflow", MAX // 1000)
        # Short and reverting external replies use synthetic bytecode in their own snapshot.
        with isolated(self.rpc):
            self.real = False
            for case, code, reason, data in [
                ("reverted", "602a5f526001601ffd", "execution reverted", "0x2a"),
                ("empty", "5f5ff3", None, "0x"),
                ("31-bytes", "602a5f52601f6001f3", None, "0x"+word(42)[1:].hex()),
                ("32-bytes", "602a5f5260205ff3", None, raw(42)),
                ("33-bytes", "602a5f5260ff60205360215ff3", None, raw(42)+"ff"),
                ("static-write", "5f5f55", "StateChangeDuringStaticCall", "0x"),
            ]:
                self.rpc.call("anvil_setCode", self.token, "0x"+code)
                assert self.rpc.call("eth_getCode", self.token, "latest") == "0x"+code
                self.prices("mock", case, 10, reply=(reason, data))
        self.real = True
        self.install("funded")
        for op in operation_list(a, b, c):
            self.lp("ledger", *op)
        self.prices("live", "after-lp", 10**15)
        return self.rows, probes


def compare():
    version = toolchain.activate()["anvil"]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        users = rpc.call("eth_accounts")[:4]
        images, info = artifacts(rpc)
        info.update(anvil=version, hardfork="Cancun", users=users, probes={}, ledger=STATES["funded"])
        token = deploy(rpc, users[0], images, "token", info)
        trials = {}
        for label in ("exchange", "v1"):
            with isolated(rpc):
                pool = deploy(rpc, users[0], images, label, info)
                trials[label], info["probes"][label] = Trial(
                    rpc, label, pool, token, users, info["selectors"]).run()
    assert info["images"]["exchange"]["address"] == info["images"]["v1"]["address"]
    common = ["phase\tmethod\tcase\tresult\tstatic\tlogs\tqueries\texchange\tv1\tdelta"]
    differences = ["phase\tmethod\tcase\tprofile\tresult\tstatic\tlogs\tqueries\tgas"]
    for x, y in zip(trials["exchange"], trials["v1"], strict=True):
        assert x[:3] == y[:3]
        if x[:-1] == y[:-1]:
            common.append("\t".join(map(str, [*x, y[-1], x[-1] - y[-1]])))
        else:
            assert x[1] in QUOTES and x[2] in ("before-setup", "31-bytes")
            for profile, row in [("exchange", x), ("v1", y)]:
                differences.append("\t".join(map(str, [*row[:3], profile, *row[3:]])))
    assert len(differences) == 17
    assert {row[1] for row in trials["exchange"]} == set(info["selectors"]) - {"Transfer", "Approval"}
    return {"gas.tsv": "\n".join(common)+"\n", "differences.tsv": "\n".join(differences)+"\n",
            "record.json": json.dumps(info, indent=2, sort_keys=True)+"\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without Python -O")
    for name, content in compare().items():
        if name.endswith(".tsv"):
            print(content, end="")
        target = OUT / name
        if args.check and target.read_bytes() != content.encode():
            raise SystemExit(f"{name} differs")
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            target.write_text(content)


if __name__ == "__main__":
    main()
