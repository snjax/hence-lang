"""Anvil fragment comparison of nine standalone LP methods against the historical V1 exchange."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from inventory import raw, static
from run import MAX, chain, check_gas_schedule, hexfile, isolated, toolchain, word

EXCHANGE = toolchain.ROOT / "experiment/uniswap"
OUT = Path(__file__).resolve().parent / "results/v1-lp"
POOL = "0x" + "00" * 18 + "feed"
METADATA = {name: int.from_bytes(value.ljust(32, b"\0"), "big") for name, value in
            [("name", b"Uniswap V1"), ("symbol", b"UNI-V1")]} | {"decimals": 18}
WRITES = {"approve", "transfer", "transferFrom"}
STATES = {
    "funded": {"balances": {"alice": 10**24 - 19, "bob": 19}, "allowances": [["alice", "bob", 7]]},
    "maximum": {"balances": {"alice": MAX}, "allowances": [["alice", "bob", MAX]]},
    "empty": {"balances": {}, "allowances": []},
}


def address(n):
    return f"0x{n:040x}"


def calldata(selectors, method, args):
    return selectors[method] + "".join(word(n).hex() for n in args)


def artifacts(rpc, alice):
    origin = json.loads((EXCHANGE / "results.json").read_text())["upstream"]
    upstream = EXCHANGE / "upstream"
    for name, digest in origin["sha256"].items():
        assert hashlib.sha256((upstream / name).read_bytes()).hexdigest() == digest, name
    code = {"exchange": hexfile(EXCHANGE / "original.hex"),
            "fragment": hexfile(toolchain.ROOT / "backend/lp.runtime.hex")}
    init = hexfile(upstream / "exchange.txt")
    assert rpc.query({"from": alice, "data": "0x" + init.hex(), "gas": hex(5_000_000)}) == (
        True, "0x" + code["exchange"].hex())
    abi = json.loads((upstream / "uniswap_exchange.json").read_text())
    selectors = {}
    methods = {"name": "", "symbol": "", "decimals": "", "totalSupply": "", "balanceOf": "address",
               "allowance": "address,address", "approve": "address,uint256", "transfer": "address,uint256",
               "transferFrom": "address,address,uint256", "Transfer": "address,address,uint256",
               "Approval": "address,address,uint256"}
    for name, inputs in methods.items():
        item, = [m for m in abi if m.get("name") == name]
        assert ",".join(x["type"] for x in item["inputs"]) == inputs
        digest = rpc.keccak(f"{name}({inputs})".encode())
        if name in ("Transfer", "Approval"):
            assert item["type"] == "event" and not item["anonymous"]
            assert [x["indexed"] for x in item["inputs"]] == [True, True, False]
            selectors[name] = digest
        else:
            assert item["type"] == "function" and item["constant"] == (name not in WRITES) and not item["payable"]
            output = "bool" if name in WRITES else "bytes32" if name in ("name", "symbol") else "uint256"
            assert [x["type"] for x in item["outputs"]] == [output]
            selectors[name] = digest[:10]
    return code, {"origin": origin, "selectors": selectors,
                  "runtimeSHA256": {k: hashlib.sha256(v).hexdigest() for k, v in code.items()}}


def operation_list(a, b, c):
    return [
        ("name", "metadata", a, ()), ("symbol", "metadata", a, ()), ("decimals", "metadata", a, ()),
        ("totalSupply", "supply", a, ()), ("balanceOf", "owner", b, (a,)), ("balanceOf", "zero", a, (0,)),
        ("allowance", "initial", c, (a, b)), ("transfer", "self", a, (a, 1)),
        ("transfer", "amount-zero", a, (b, 0)), ("transfer", "regular", a, (b, 10)),
        ("transfer", "recipient-zero", a, (0, 1)), ("approve", "clear", a, (b, 0)),
        ("transferFrom", "no-allowance", b, (a, c, 1)), ("transferFrom", "amount-zero", b, (a, c, 0)),
        ("approve", "maximum", a, (b, MAX)), ("transferFrom", "self", b, (a, a, 2)),
        ("transferFrom", "regular", b, (a, c, 3)), ("allowance", "after-maximum", c, (a, b)),
        ("transferFrom", "maximum", b, (a, c, MAX)), ("transferFrom", "owner-no-approval", a, (a, b, 1)),
        ("approve", "self", a, (a, 1)), ("transferFrom", "owner", a, (a, b, 1)),
        ("approve", "spender-zero", a, (0, 4)), ("approve", "replace", a, (b, 3)),
        ("transferFrom", "exact", b, (a, b, 3)), ("transfer", "maximum", c, (a, MAX)),
        ("balanceOf", "final", c, (b,)), ("allowance", "final", a, (a, b)),
    ]


class Ledger:
    def __init__(self, initial, names):
        def key(x):
            if x in names:
                return names[x]
            if not re.fullmatch(r"0x[0-9a-fA-F]{40}", x):
                raise ValueError(f"invalid address: {x}")
            return int(x, 16)

        if set(initial) != {"balances", "allowances"}:
            raise ValueError("expected balances and allowances")
        self.bal = {key(k): n for k, n in initial["balances"].items()}
        self.cap = {(key(a), key(b)): n for a, b, n in initial["allowances"]}
        if len(self.bal) != len(initial["balances"]) or len(self.cap) != len(initial["allowances"]):
            raise ValueError("duplicate resolved key")
        if any(type(n) is not int or not 0 <= n <= MAX for n in [*self.bal.values(), *self.cap.values()]):
            raise ValueError("amount must fit uint256")
        self.supply = sum(self.bal.values())
        if self.supply > MAX:
            raise ValueError("LP totalSupply exceeds uint256")
        for n in names.values():
            self.bal.setdefault(n, 0)
        a, b = names["alice"], names["bob"]
        for k in [(a, b), (a, a), (a, 0)]:
            self.cap.setdefault(k, 0)

    def reads(self):
        for method, value in METADATA.items():
            yield method, (), value
        yield "totalSupply", (), self.supply
        for owner, value in self.bal.items():
            yield "balanceOf", (owner,), value
        for pair, value in self.cap.items():
            yield "allowance", pair, value

    def step(self, selectors, method, sender, args):
        if method not in WRITES:
            value, = [v for name, key, v in self.reads() if (name, key) == (method, args)]
            return (True, raw(value)), []
        if method == "approve":
            src, dst, n = sender, *args
            self.cap[src, dst] = n
            event = "Approval"
        else:
            src, dst, n = args if method == "transferFrom" else (sender, *args)
            if n > self.bal[src] or (method == "transferFrom" and n > self.cap[src, sender]):
                return (False, "0x"), []
            self.bal[src] -= n
            self.bal[dst] += n
            if method == "transferFrom":
                self.cap[src, sender] -= n
            event = "Transfer"
        assert sum(self.bal.values()) == self.supply
        return (True, raw(1)), [{"address": POOL, "topics": [selectors[event], raw(src), raw(dst)], "data": raw(n)}]


def storage_keys(rpc, fragment, ledger):
    def pair(x, y):
        return int(rpc.keccak(word(x) + word(y)), 16)

    keys = {}
    for name, args, _ in ledger.reads():
        if name == "balanceOf":
            k = 2 + args[0] if fragment else pair(4, args[0])
        elif name == "allowance":
            a, b = args
            k = pair(a, b) | (1 << 161) if fragment else pair(pair(5, a), b)
        elif name == "totalSupply":
            k = 1 if fragment else 3
        elif fragment:
            continue
        else:
            k = list(METADATA).index(name)
        keys[name, args] = k
    assert len(keys) == len(set(keys.values()))
    return keys


def probes(rpc, selectors, a, b, fragment):
    rows = {}
    for method, args in [("balanceOf", (a,)), ("allowance", (a, b)), ("approve", (b, 1)),
                         ("transfer", (b, 1)), ("transferFrom", (a, b, 1))]:
        data = calldata(selectors, method, args)
        dirty = calldata(selectors, method, (1 << 160 | args[0], *args[1:]))
        for case, payload, value in [("short", data[:-64], 0), ("dirty", dirty, 0), ("value", data, 1)]:
            out = rpc.query({"to": POOL, "from": address(a), "data": payload, "value": hex(value)})
            if fragment:
                assert out == (False, "0x"), (case, method, out)
            rows[f"{method}.{case}"] = out
    return rows


def measure(rpc, names, selectors, initial, fragment, code):
    ledger = Ledger(initial, names)
    keys = storage_keys(rpc, fragment, ledger)
    rpc.call("anvil_setCode", POOL, "0x" + code.hex())
    assert rpc.call("eth_getCode", POOL, "latest") == "0x" + code.hex()
    for name, args, value in ledger.reads():
        if (name, args) in keys and value:
            rpc.call("anvil_setStorageAt", POOL, raw(keys[name, args]), raw(value))

    def verify(label):
        queries = []
        for name, args, value in ledger.reads():
            data = calldata(selectors, name, args)
            queries.append(("eth_call", [{"to": POOL, "data": data}, "latest"], raw(value)))
            if (name, args) in keys:
                queries.append(("eth_getStorageAt", [POOL, raw(keys[name, args]), "latest"], raw(value)))
        rpc.check(queries, label)

    verify("initial")
    a, b, c = [names[k] for k in ("alice", "bob", "carol")]
    extra = probes(rpc, selectors, a, b, fragment)
    helper = rpc.call("eth_accounts")[3]
    costs = []
    for method, case, sender, args in operation_list(a, b, c):
        # V1 attempts its first write after checking funds, before checking the allowance.
        read = method not in WRITES
        owner = args[0] if method == "transferFrom" else sender
        funded = read or method == "approve" or ledger.bal[owner] >= args[-1]
        expected, logs = ledger.step(selectors, method, sender, args)
        tx = {"from": address(sender), "to": POOL, "data": calldata(selectors, method, args), "gas": hex(150_000)}
        static(rpc, tx, helper, {"group": "read" if read else "write", "ok": funded,
                                 "output": expected[1] if read else "0x"})
        observed = rpc.query(tx)
        assert observed == expected, (case, tx, expected, observed)
        receipt = rpc.send(tx)
        assert receipt["status"] == hex(int(expected[0])) and chain.logs(receipt) == logs, receipt
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == expected[1] and not trace.get("calls"), trace
        assert trace.get("error") == (None if expected[0] else "execution reverted"), trace
        verify(case)
        static_result = "ok" if read else "violation" if funded else "revert"
        costs.append((method, case, "ok" if expected[0] else "revert", static_result, int(receipt["gasUsed"], 16)))
    return costs, extra


def compare(states):
    version = toolchain.activate()["anvil"]
    lines = ["state\tmethod\tcase\tresult\tstatic\tfragment\texchange\tdelta"]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        accounts = rpc.call("eth_accounts")[:3]
        names = {k: int(v, 16) for k, v in zip(("alice", "bob", "carol"), accounts, strict=True)}
        names.update(zero=0, pool=int(POOL, 16))
        code, info = artifacts(rpc, accounts[0])
        info.update(anvil=version, hardfork="Cancun", initial=states, aliases={k: address(v) for k, v in names.items()},
                    operations=operation_list(*[names[k] for k in ("alice", "bob", "carol")]), probes={})
        for state, initial in states.items():
            costs, info["probes"][state] = {}, {}
            for label, rt in code.items():
                with isolated(rpc):
                    costs[label], info["probes"][state][label] = measure(
                        rpc, names, info["selectors"], initial, label == "fragment", rt)
            for x, y in zip(costs["fragment"], costs["exchange"], strict=True):
                assert x[:-1] == y[:-1]
                lines.append("\t".join(map(str, [state, *x, y[-1], x[-1] - y[-1]])))
    return {"gas.tsv": "\n".join(lines) + "\n", "record.json": json.dumps(info, indent=2, sort_keys=True) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--state", type=Path, help="single JSON balances and allowances object")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("run without Python -O")
    records = compare({"custom": json.loads(args.state.read_text())} if args.state else STATES)
    print(records["gas.tsv"], end="")
    for name, content in records.items():
        if args.check and (OUT / name).read_bytes() != content.encode():
            raise SystemExit(f"{name} differs")
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(content)


if __name__ == "__main__":
    main()
