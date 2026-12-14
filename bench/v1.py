"""V1 profile on Cancun. Check actual nested calls, events, state and gas."""
import argparse
import hashlib
import json
from pathlib import Path

from compare import compare
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain

BACKEND = toolchain.ROOT / "backend"
ORIGINAL = toolchain.ROOT / "experiment/uniswap"
META = json.loads((BACKEND / "v1.json").read_text())
SUPPLY = 10**24
ETH = 10**18
GAS = hex(5_000_000)
DEADLINE = MAX
POOL, A, B = [f"0x{address:040x}" for address in (256, 30, 40)]
ABI = [f"{name}(uint256,uint256)" for name in ("seed", "swapA", "swapB", "buyA", "buyB")] + [
    "reservesA()", "reservesB()", "totalShares()", "balanceOf(address)"]
EXTRA = [
    "approve(address,uint256)", "allowance(address,address)", "transfer(address,uint256)",
    "transferFrom(address,address,uint256)", "register(address,address)", "totalSupply()",
    "addLiquidity(uint256,uint256,uint256)", "ethToTokenSwapInput(uint256,uint256)",
    "ethToTokenSwapOutput(uint256,uint256)", "tokenToEthSwapInput(uint256,uint256,uint256)",
    "tokenToEthSwapOutput(uint256,uint256,uint256)",
]
EVENTS = ["Transfer(address,address,uint256)", "Seed(address,uint256,uint256)",
          "Swap(address,address,uint256,uint256)"]


def words(*args):
    return "0x" + "".join(chain.word(arg) for arg in args)


def digest(code):
    return hashlib.sha256(code).hexdigest()


def amount(receipt):
    return int(receipt["gasUsed"], 16)


def quote(x, y, n, buy, *, net_permille=997):
    if buy:
        return 1000 * x * n // (net_permille * (y - n)) + 1
    return net_permille * n * y // (1000 * x + net_permille * n)


def trades(a, b, *, net_permille=997):
    """Use tight bounds in both directions. Each quote uses the actual post-trade reserves."""
    for name, n in [("swapA", ETH // 10), ("swapB", ETH // 20),
                    ("buyB", ETH // 50), ("buyA", ETH // 100)]:
        forward = name in ("swapA", "buyB")
        buy = name.startswith("buy")
        x, y = (a, b) if forward else (b, a)
        answer = quote(x, y, n, buy, net_permille=net_permille)
        dx, dy = (answer, n) if buy else (n, answer)
        x, y = x + dx, y - dy
        a, b = (x, y) if forward else (y, x)
        yield name, n, answer, dx, dy, forward, a, b


class Chain:
    def __init__(self, rpc):
        self.rpc = rpc
        self.owner, self.other = rpc.call("eth_accounts")[:2]
        self.ids = {sig.split("(")[0]: rpc.keccak(sig.encode())[:10] for sig in ABI + EXTRA}
        self.events = {sig.split("(")[0]: rpc.keccak(sig.encode()) for sig in EVENTS}
        self.selectors = {sig: self.ids[sig.split("(")[0]][2:] for sig in ABI}
        assert self.selectors == {item["signature"]: f"{item['selector']:08x}"
                                  for item in META["methods"].values()}

    def data(self, name, *args):
        return self.ids[name] + words(*args)[2:]

    def tx(self, target, data, value=0):
        tx = {"from": self.owner, "gas": GAS, "data": data, "value": hex(value)}
        return dict(tx, to=target) if target else tx

    def event(self, target, name, topics, *data):
        return {"address": target, "topics": [self.events[name], *[words(t) for t in topics]],
                "data": words(*data)}

    def deploy(self, creation, runtime, nonpayable=True):
        tx = self.tx(None, "0x" + creation.hex())
        if nonpayable:
            assert self.rpc.query(dict(tx, value="0x1")) == (False, "0x")
        receipt = self.rpc.send(tx)
        assert receipt["status"] == "0x1" and not receipt["logs"]
        addr = receipt["contractAddress"]
        assert self.rpc.call("eth_getCode", addr, "latest") == "0x" + runtime.hex()
        return addr, amount(receipt)

    def install(self, target, code):
        expected = "0x" + code.hex()
        self.rpc.call("anvil_setCode", target, expected)
        assert self.rpc.call("eth_getCode", target, "latest") == expected, target

    def tokens(self, pool, assets):
        # Install the certified fixed-supply layout at the addresses used by the DSL.
        code = hexfile(BACKEND / "token.runtime.hex")
        key = self.rpc.keccak(bytes.fromhex(words(self.owner, 0)[2:]))
        for token in assets:
            self.install(token, code)
            self.rpc.call("anvil_setStorageAt", token, key, words(SUPPLY))
            assert self.rpc.call("eth_getStorageAt", token, key, "latest") == words(SUPPLY)
            self.approve(token, pool, MAX)

    def approve(self, asset, pool, limit):
        tx = self.tx(asset, self.data("approve", pool, limit))
        assert self.rpc.send(tx)["status"] == "0x1"
        self.views([(asset, "allowance", (self.owner, pool), limit)])

    def call(self, target, name, *args, value=0, reply="0x", success=True):
        tx = self.tx(target, self.data(name, *args), value)
        expected = (success, reply)
        actual = self.rpc.query(tx)
        assert actual == expected, (name, args, expected, actual)
        rc = self.rpc.send(tx)
        assert rc["status"] == hex(int(success)), (tx, rc)
        trace = self.rpc.call("debug_traceTransaction", rc["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == reply, trace
        assert trace.get("error") == (None if success else "execution reverted"), trace
        return rc, trace.get("calls", [])

    def pull_error(self, asset, n):
        # No two pulls in these profiles use the same token. After rollback its
        # allowance and balance are exactly the inputs to the failed pull.
        def read(name, *args):
            ok, result = self.rpc.query(self.tx(asset, self.data(name, *args)))
            assert ok
            return int(result, 16)

        limit = read("allowance", self.owner, self.pool)
        if limit < n:
            selector = self.rpc.keccak(b"ERC20InsufficientAllowance(address,uint256,uint256)")[:10]
            return selector + words(self.pool, limit, n)[2:]
        balance = read("balanceOf", self.owner)
        assert balance < n
        selector = self.rpc.keccak(b"ERC20InsufficientBalance(address,uint256,uint256)")[:10]
        return selector + words(self.owner, balance, n)[2:]

    def nested(self, calls, steps):
        assert len(calls) == len(steps), (calls, steps)
        for actual, (asset, pull, n, ok) in zip(calls, steps):
            data = (self.data("transferFrom", self.owner, self.pool, n) if pull
                    else self.data("transfer", self.owner, n))
            assert actual["type"] == "CALL" and actual["from"] == self.pool and actual["to"] == asset, actual
            assert int(actual.get("value", "0x0"), 16) == 0 and not actual.get("calls")
            assert actual["input"] == data, actual
            assert actual.get("error") == (None if ok else "execution reverted"), actual
            assert ok or pull
            assert actual["output"] == (words(1) if ok else self.pull_error(asset, n)), actual

    def closed_reads(self, assets, seed_args, shares, swap_name, dx, paid):
        # Local mock token. Read totalShares() on CALLER via STATICCALL with
        # the four bytes at [28,32), discard the result, and return true.
        selector = self.data("totalShares")
        observer = bytes.fromhex("63" + selector[2:] + "5f525f5f6004601c335afa5060015f5260205ff3")
        with isolated(self.rpc):
            for token in assets:
                self.install(token, observer)
            for method, args, reply, tokens in [
                ("seed", seed_args, "0x", assets),
                (swap_name, (dx, paid), words(paid), assets[:2]),
            ]:
                _, calls = self.call(self.pool, method, *args, reply=reply)
                assert [c["to"] for c in calls] == tokens
                for token, outer in zip(tokens, calls):
                    assert outer["type"] == "CALL" and outer["output"] == words(1)
                    inner, = outer["calls"]
                    assert inner["type"] == "STATICCALL" and inner["from"] == token, inner
                    assert inner["to"] == self.pool and inner["input"] == selector, inner
                    assert inner.get("error") == "execution reverted", inner
                    assert inner.get("output", "0x") == "0x" and not inner.get("calls"), inner
                self.views([(self.pool, "totalShares", (), shares)])

    def views(self, queries):
        self.rpc.check([("eth_call", [self.tx(to, self.data(name, *args)), "latest"], words(result))
                        for to, name, args, result in queries], "views")

    def check_abi(self, name, *args, target=POOL):
        data = self.data(name, *args)
        tx = self.tx(target, data)
        query = self.rpc.query
        expected = query(tx)
        assert expected[0] and query(dict(tx, data=data+"01fe")) == expected, name
        assert query(dict(tx, value="0x1")) == (False, "0x"), name
        bad = [data[:k] for k in range(2, len(data), 2)]
        prefix = int(data[2:10], 16)
        for bit in range(32):
            sel = f"{prefix ^ (1 << bit):08x}"
            assert sel not in self.selectors.values()
            bad.append("0x" + sel + data[10:])
        if name + "(address)" in self.selectors:
            bad.append(self.data(name, 2**160))
        # Batch RPCs so checking every truncation stays cheap.
        payload = [dict(id=k, jsonrpc="2.0", method="eth_call", params=[dict(tx, data=x), "latest"])
                   for k, x in enumerate(bad)]
        answers = sorted(self.rpc.request(payload), key=lambda row: row["id"])
        assert len(answers) == len(payload)
        for index, row in enumerate(answers):
            err = row.get("error", {})
            assert row["id"] == index and err.get("code") == 3 and err.get("data") == "0x", (name, row)


class Profile(Chain):
    pool = POOL

    def state(self, a=0, b=0, shares=0, allowanceB=MAX, allowanceA=MAX):
        checks = [(POOL, "reservesA", (), a), (POOL, "reservesB", (), b),
                  (POOL, "totalShares", (), shares), (POOL, "balanceOf", (self.owner,), shares),
                  (POOL, "balanceOf", (self.other,), 0)]
        for asset, funds, limit in [(A, a, allowanceA), (B, b, allowanceB)]:
            checks.extend([(asset, "balanceOf", (POOL,), funds),
                           (asset, "balanceOf", (self.owner,), SUPPLY-funds),
                           (asset, "allowance", (self.owner, POOL), limit)])
        self.views(checks)

    def action(self, name, n, limit, dx, dy, forward=True):
        seed = name == "seed"
        paid, sent = (A, B) if forward else (B, A)
        rc, calls = self.call(POOL, name, n, limit, reply="0x" if seed else words(limit))
        self.nested(calls, [(paid, True, dx, True), (sent, seed, dy, True)])
        event = self.event(POOL, "Seed" if seed else "Swap",
                           [self.owner] if seed else [self.owner, paid], dx, dy)
        expected = [self.event(paid, "Transfer", [self.owner, POOL], dx),
                    self.event(sent, "Transfer", [self.owner, POOL] if seed else [POOL, self.owner], dy),
                    event]
        assert chain.logs(rc) == expected, (rc, expected)
        return amount(rc)

    def fail(self, name, a, b, steps=()):
        rc, calls = self.call(POOL, name, a, b, success=False)
        self.nested(calls, steps)
        assert not rc["logs"]
        return amount(rc)

    def suite(self, init, runtime):
        _, deploy = self.deploy(init, runtime)
        self.install(POOL, runtime)
        self.tokens(POOL, [A, B])
        self.state()
        a = shares = 20 * ETH
        b = 37 * ETH
        self.closed_reads([A, B], (a, b), shares, "swapA", ETH, quote(a, b, ETH, False))
        self.check_abi("seed", a, b)
        failures = {"empty": self.fail("swapA", 1, 1), "zero": self.fail("seed", a, 0)}
        self.approve(B, POOL, 0)
        self.approve(A, POOL, a)
        failures["second"] = self.fail("seed", a, b, [(A, True, a, True), (B, True, b, False)])
        self.state(allowanceA=a, allowanceB=0)
        self.approve(B, POOL, MAX)
        self.approve(A, POOL, MAX)
        with isolated(self.rpc):
            self.action("seed", 997, 2, 997, 2)
            self.fail("buyB", 1, 1000)
            self.action("buyB", 1, 1001, 1001, 1)
            self.state(1998, 1, 997)
        writes = {"seed": self.action("seed", a, b, a, b)}
        self.state(a, b, shares)
        for method in ("reservesA", "reservesB", "totalShares"):
            self.check_abi(method)
        self.check_abi("balanceOf", self.owner)
        for method in ("buyA", "buyB"):
            self.check_abi(method, 1, MAX)
        for method in ("swapA", "swapB"):
            self.check_abi(method, ETH, 1)
        failures["again"] = self.fail("seed", 1, 1)
        failures["dust"] = self.fail("swapB", 1, 1)
        failures["min"] = self.fail("swapA", ETH, 0)
        failures["max"] = self.fail("buyB", b, MAX)
        for dx in [2**161-1, 2**161, MAX]:
            self.fail("swapA", dx, b-1, [(A, True, dx, False)])
            self.fail("swapA", dx, b)
        self.state(a, b, shares)
        for name, n, limit, dx, dy, forward, a, b in trades(a, b):
            failures[name] = self.fail(name, n, limit + (1 if name.startswith("swap") else -1))
            writes[name] = self.action(name, n, limit, dx, dy, forward)
            self.state(a, b, shares)
        reads = {}
        for name, args, value in [("reservesA", (), a), ("reservesB", (), b),
                                  ("totalShares", (), shares), ("balanceOf", (self.owner,), shares),
                                  ("balanceOf", (self.other,), 0)]:
            rc, calls = self.call(POOL, name, *args, reply=words(value))
            assert not calls and not rc["logs"]
            reads[name if value else "balanceOf.other"] = amount(rc)
        return dict(deploy=deploy, writes=writes, reads=reads, failures=failures)


def registry():
    abi = {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers"]}}
    init, rt, _ = toolchain.compile_json("solc", "V1Registry", {
        "evmVersion": "cancun", "optimizer": {"enabled": True, "runs": 200}, "outputSelection": abi})
    return bytes.fromhex(init), bytes.fromhex(rt)


def historical(rpc):
    """Context only. ETH is one side of the historical pool, not a second ERC-20."""
    c = Chain(rpc)
    source = ORIGINAL / "upstream/exchange.txt"
    assert digest(source.read_bytes()) == "2fe3e203b0dffba65212270ed0460962bde22799999ff42c1cc1bb6dccef07f5"
    creation, runtime = hexfile(source), hexfile(ORIGINAL / "original.hex")
    pool, deploy = c.deploy(creation, runtime, nonpayable=False)
    factory, _ = c.deploy(*registry())
    c.tokens(pool, [B])
    rc, _ = c.call(factory, "register", B, pool)
    a = shares = 20 * ETH
    b = 37 * ETH
    seed, _ = c.call(pool, "addLiquidity", 1, b, DEADLINE, value=a, reply=words(shares))
    writes = {"seed": amount(seed)}

    def check():
        assert int(rpc.call("eth_getBalance", pool, "latest"), 16) == a
        c.views([(pool, "totalSupply", (), shares), (pool, "balanceOf", (c.owner,), shares),
                 (B, "balanceOf", (pool,), b), (B, "balanceOf", (c.owner,), SUPPLY-b)])

    check()
    for name, n, limit, dx, dy, forward, a, b in trades(a, b):
        selector = ("ethToToken" if forward else "tokenToEth") + ("SwapInput" if name.startswith("swap")
                                                                 else "SwapOutput")
        args = (dy, DEADLINE) if forward else (n, limit, DEADLINE)
        result, _ = c.call(pool, selector, *args, value=dx if forward else 0, reply=words(limit))
        writes[name] = amount(result)
        check()
    return dict(deploy=deploy, setup_via_registry=amount(rc), writes=writes, runtime_bytes=len(runtime),
                creation_bytes=len(creation), creation_sha256=digest(creation), runtime_sha256=digest(runtime))


def run(experiment=None):
    versions = toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        harness = Profile(rpc)
        creation, runtime = [hexfile(BACKEND / f"v1.{kind}.hex") for kind in ("creation", "runtime")]
        assert digest(creation) == META["creation_sha256"] and digest(runtime) == META["runtime_sha256"]
        variants = {(creation, runtime): ["candidate"]}
        if experiment is not None:
            variants.setdefault(experiment, []).append("experimental")
        for compiler, (init, deployed, selectors) in toolchain.builds("V1"):
            assert harness.selectors == selectors
            variants.setdefault((bytes.fromhex(init), bytes.fromhex(deployed)), []).append(compiler)
        results = []
        print(f"{'first equivalent config':26} {'init':>5} {'code':>5} {'deploy':>7} "
              f"{'writes':>9} {'reads':>7} {'failures':>8}")
        for (init, code), labels in variants.items():
            with isolated(rpc):
                try:
                    row = harness.suite(init, code)
                except Exception as error:
                    raise RuntimeError(f"measurement failed for {labels}") from error
            totals = {k: sum(row[k].values()) for k in ("writes", "reads", "failures")}
            print(f"{labels[0]:26} {len(init):5} {len(code):5} {row['deploy']:7} "
                  f"{totals['writes']:9} {totals['reads']:7} {totals['failures']:8}", flush=True)
            results.append(dict(settings=labels, creation_bytes=len(init), runtime_bytes=len(code),
                                creation_sha256=digest(init), runtime_sha256=digest(code), totals=totals, **row))
        with isolated(rpc):
            context = historical(rpc)
        print("ETH/ERC20 V1 (different ABI and assets, for context only)", context)
    return dict(profile="two ERC20, one provider, no LP transfers or routes",
                tools=versions, fork="cancun",
                token_sha256=digest(hexfile(BACKEND / "token.runtime.hex")),
                results=results, historical_eth_context=context)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--require-group-win", action="store_true")
    parser.add_argument("--require-call-win", action="store_true",
                        help="require lower deployment and every successful measured call")
    args = parser.parse_args()
    report = run()
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    compare(report["results"], args.require_group_win, args.require_call_win)


if __name__ == "__main__":
    main()
