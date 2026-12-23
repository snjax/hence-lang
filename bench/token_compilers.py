"""Replay a six-method fixed-supply token on Cancun with four compilers."""
import argparse
import json
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import indent

from fixed_profile import RESULTS, SOURCES, digest, package, static_observation
from measured_compilers import TOOLS, add_references, tsv
from run import MAX, chain, check_gas_schedule, execute, toolchain
from scenario import Case, Model, ZERO, scenarios, signature, validation, word
from share_pool import direct_limits
from test_fixed_token import check_abi

OUT = RESULTS / "token_compilers"
VIEWS = ("totalSupply", "balanceOf", "allowance")
SUPPLY = 10**24


def skip_redundant(text, sol):
    """Check self-transfers without touching balances. Skip the allowance lookup for zero."""
    space = "        " if sol else "  "

    def wrap(text, before, after, condition):
        start = text.index(space + before)
        block = text[start:text.index(space + after, start)]
        assert block and text.count(block) == 1
        header = f"if ({condition})" if sol else f"if {condition} then"
        return text.replace(block, space + header + " {\n" + indent(block, space[:4]) + space + "}\n")

    money = "uint256 funds" if sol else "const funds"
    permitted = "uint256 permitted" if sol else "const permitted"
    move = "return move(owner," if sol else "move(owner,"
    text = wrap(text, "unchecked {" if sol else "storage.balances[owner] :=",
                "emit Transfer", "owner != dst" if sol else "owner <> dst")
    nonzero = "value != 0" if sol else "value <> 0"
    text = wrap(text, money, "emit Transfer", nonzero)
    return wrap(text, permitted, move, nonzero)


def references(strict):
    """Give the Solidity compilers direct balances and the same tagged pair key as Fixed."""
    sol = (SOURCES / "Token.sol").read_text()
    lithe = (SOURCES / "Token.lithe").read_text()
    store = '        assembly ("memory-safe") { tstore(0, 0) }\n'
    guard = "  transient.guard.locked := false;\n"
    assert sol.count(store) == lithe.count(guard) == 2
    if not strict:
        sol = sol.replace(store, "")
        lithe = lithe.replace(guard, "").replace("transient storage guard is record { locked : bool; }\n", "")
    array = sol.replace("mapping(address => uint256) private balances", "uint256[2**160] private balances")
    for key in ("msg.sender", "owner", "dst"):
        assert f"balances[{key}]" in array
        array = array.replace(f"balances[{key}]", f"balances[uint160({key})]")
    variants = {"sol": {"mapping": sol, "array": array, "tag": direct_limits(SOURCES, array)},
                "lithe": {"mapping": lithe}}
    for ext, layouts in variants.items():
        layouts.update({key+"-skip": skip_redundant(text, ext == "sol") for key, text in layouts.items()})
    return variants


def fixed_image(path, verify):
    source, native, abi, init, rt = package("Token", path, verify, "fixed",
                                           expected_calls=None if verify else 100,
                                           allow_constructor_suffix=True)
    check_abi(abi)
    assumptions = json.loads((path / "assumptions.json").read_bytes())
    assert assumptions["profile"] == "local" and assumptions["totality"] == "PairHistory.Total"
    assert assumptions["requires"] == ["LP.Separate", "PairHistory.Covers"]
    report = dict(source_sha256=source, native_obligations=native, abi=abi, sources={},
                  trust_sha256=digest((path / "trust.json").read_bytes()),
                  assumptions_sha256=digest((path / "assumptions.json").read_bytes()))
    return init, rt, report


def candidates(path, verify, strict):
    init, rt, report = fixed_image(path, verify)
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        ids = {signature(e): rpc.keccak(signature(e).encode())[2:10]
               for e in report["abi"] if e["type"] == "function"}
    images = {(init, rt): ["fixed"]}
    add_references("Token", references(strict), ids, check_abi, report, images)
    return images, report


class Ledger(Model):
    """Address zero participates like any other account. There is no supply burn."""
    def step(self, case):
        method, caller, args = case.method, case.sender, case.args
        if method in VIEWS or method == "invalid" or case.value:
            return super().step(case)
        if method == "approve":
            spender, n = args
            self.allowances[caller, spender] = n
            return True, "0x"+word(1), [self.event("Approval", caller, spender, n)]
        assert method in ("transfer", "transferFrom")
        src, dst, n = args if method == "transferFrom" else (caller, *args)
        limit = self.allowances[src, caller] if method == "transferFrom" else MAX
        if n > min(self.balances[src], limit):
            return False, "0x", []
        if limit != MAX:
            self.allowances[src, caller] -= n
        self.balances = {a: old + n*((a == dst)-(a == src)) for a, old in self.balances.items()}
        return True, "0x"+word(1), [self.event("Transfer", src, dst, n)]

    def check(self, rpc, selectors, label):
        assert sum(self.balances.values()) == self.supply
        assert all(0 <= x <= MAX for x in (*self.balances.values(), *self.allowances.values()))
        reads = [("totalSupply", (), self.supply)]
        reads.extend(("balanceOf", (a,), n) for a, n in self.balances.items())
        reads.extend(("allowance", pair, n) for pair, n in self.allowances.items())
        rpc.check([("eth_call", [{"to": self.contract, "data": Case("", ZERO, method, args).encode(selectors)},
                                 "latest"], "0x"+word(n)) for method, args, n in reads], label)


def workload(actors):
    """Adapt the existing ERC-20 mix to an ABI without metadata or zero-address checks."""
    a, b, _ = actors
    for case in scenarios(actors, SUPPLY):
        if case.label.startswith(("metadata.", "abi.", "call.")):
            continue
        # The delegated transfer to address zero spends ten units of the allowance.
        if case.label == "transferFrom.consume":
            case = Case(case.label, b, case.method, (a, b, 45))
        yield replace(case, label=case.label.replace("invalid", "zero"))
    yield Case("transfer.toZero", a, "transfer", (ZERO, 20))
    yield Case("balance.atZero", a, "balanceOf", (ZERO,))
    yield Case("allowance.toZero", b, "allowance", (a, ZERO))


def deploy(rpc, init, rt, actors, topics, supply, tail=""):
    tx = {"from": actors[0], "data": "0x"+init.hex()+word(supply)+tail, "gas": hex(1_000_000)}
    receipt = execute(rpc, tx, (True, "0x"+rt.hex()))
    token = receipt["contractAddress"]
    assert rpc.call("eth_getCode", token, "latest") == "0x"+rt.hex()
    return Ledger({"supply": supply}, actors, token, topics), int(receipt["gasUsed"], 16)


def replay(rpc, init, rt, abi, strict, *, cases=workload, constructor_suffix=True):
    actors = rpc.call("eth_accounts")[:3]
    a, b, c = actors
    tags = {e["name"]: rpc.keccak(signature(e).encode())[2:10] for e in abi if e["type"] == "function"}
    topics = {e["name"]: rpc.keccak(signature(e).encode()) for e in abi if e["type"] == "event"}
    ledger, paid = deploy(rpc, init, rt, actors, topics, SUPPLY)
    ledger.check(rpc, tags, "deployment")
    rows, costs, history = [["create", "constructor", "ok"]], [paid], []

    def run(model, case, *, timed=False):
        ok, output, logs = model.step(case)
        tx = {"from": case.sender, "to": model.contract, "data": case.encode(tags),
              "value": hex(case.value), "gas": hex(2_000_000)}
        assert rpc.query(tx) == (ok, output), case
        if not case.value and case.sender != ZERO:
            view = case.method in VIEWS
            mode = "view" if view else "invalid" if case.method == "invalid" else "update"
            result = dict(mode=mode, status=ok, output=output if view else "0x")
            error = static_observation(rpc, tx, a if case.sender != a else c, result, "fixed")
            if mode == "update" and (strict or ok):
                assert error == "StateChangeDuringStaticCall", (case, error)
            # With strict None both ways to fail are fine.
            if strict is False and case.label == "transfer.insufficient":
                assert error == "execution reverted"
        receipt = rpc.send(tx)
        assert (receipt["status"], chain.logs(receipt)) == (hex(int(ok)), logs), case
        trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert not trace.get("calls") and trace.get("output", "0x") == output, case
        assert trace.get("error") == (None if ok else "execution reverted"), case
        model.check(rpc, tags, case.label)
        if timed:
            rows.append([case.label, case.method, "ok" if ok else "revert"])
            costs.append(int(receipt["gasUsed"], 16))
            history.append((tx, ok, output, logs))

    for case in cases(actors):
        run(ledger, case, timed=True)
    # Additional probes are excluded from the gas totals.
    for case in scenarios(actors, SUPPLY):
        if case.label.startswith("call."):
            tx = {"from": ZERO, "to": ledger.contract, "data": case.encode(tags)}
            assert rpc.query(tx) == (True, "0x"+word(1)), case
        elif case.label.startswith("abi."):
            run(ledger, case)
    for args, value in [(word(1)[:-2], 0), (word(1), 1)]:
        tx = {"from": a, "gas": hex(1_000_000), "data": "0x"+init.hex()+args, "value": hex(value)}
        execute(rpc, tx, (False, "0x"))
    for users, amount, tail in [([b, c, a], MAX, "01"), ([c, a, b], 0, word(17))]:
        other, _ = deploy(rpc, init, rt, users, topics, amount, tail if constructor_suffix else "")
        other.check(rpc, tags, "constructor with suffix" if constructor_suffix else "exact constructor")
        for case in validation(users, amount, abi, tags):
            run(other, case)
    return rows, costs, history


def transfer_kind(logs):
    event, = logs
    if int(event["data"], 16) == 0:
        return "zero"
    return "self" if event["topics"][1] == event["topics"][2] else "ordinary"


def tally(rows, costs, history):
    assert rows[0][1] == "constructor" and len(costs) == len(rows)
    calls = list(zip(rows[1:], costs[1:], strict=True))
    for name in (*VIEWS, "transfer", "approve", "transferFrom"):
        assert any(m == name and status == "ok" for (_, m, status), _ in calls)
        rows.append(["sum", name, "all"])
        costs.append(sum(g for (_, m, _), g in calls if m == name))
    for group in ("ordinary", "zero", "self"):
        rows.append(["sum", "moves", group])
        costs.append(sum(g for ((_, method, _), g), (_, ok, _, logs) in zip(calls, history, strict=True)
                         if ok and method in ("transfer", "transferFrom") and transfer_kind(logs) == group))
    for status in ("ok", "revert", "all"):
        rows.append(["sum", "calls", status])
        costs.append(sum(g for (_, _, ok), g in calls if status in ("all", ok)))
    rows.append(["sum", "deploy+calls", "all"])
    costs.append(costs[0]+costs[-1])


def measured_replay(init, rt, abi, strict, *, cases=workload):
    with chain.anvil() as rpc:
        assert rpc.call("eth_blockNumber") == "0x0"
        rows, costs, history = replay(rpc, init, rt, abi, strict, cases=cases)
    tally(rows, costs, history)
    return rows, costs, history


def requests_json(history):
    return json.dumps([{k: tx[k] for k in ("from", "data", "value")}
                       for tx, *_ in history], indent=2)+"\n"


def compare_profiles(first, second):
    """Compare two verified packages on the strict history, without rerunning the references."""
    report = dict(tools=toolchain.activate(), hardfork="Cancun", strict_static=True,
                  supply=str(SUPPLY), images={})
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
    columns = []
    for name, path in (("baseline", first), ("candidate", second)):
        init, rt, meta = fixed_image(path, True)
        rows, costs, history = measured_replay(init, rt, meta["abi"], True)
        common = {k: meta[k] for k in ("source_sha256", "abi", "assumptions_sha256")}
        if not columns:
            report.update(common)
            labels, baseline = rows, history
        else:
            assert all(report[k] == v for k, v in common.items())
            assert rows == labels and history == baseline, "profile history mismatch"
        report["images"][name] = dict(
            creation_sha256=digest(init), runtime_sha256=digest(rt), init_B=len(init), runtime_B=len(rt),
            native_obligations=meta["native_obligations"], trust_sha256=meta["trust_sha256"])
        columns.append(costs)
    requests = requests_json(baseline).encode()
    assert requests == (OUT/"strict"/"requests.json").read_bytes(), "strict requests changed"
    report["requests_sha256"] = digest(requests)
    report["history_sha256"] = digest(json.dumps(baseline, sort_keys=True).encode())
    gas = [["case", "method", "status", "baseline", "candidate", "delta"]]
    gas.extend([*row, a, b, b-a] for row, a, b in zip(labels, *columns, strict=True))
    return {"inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n", "gas.tsv": tsv(gas)}


def measure(path, verify, strict):
    versions = toolchain.activate()
    images, report = candidates(path, verify, strict)
    report.update(tools=versions, hardfork="Cancun", strict_static=strict, images={}, supply=str(SUPPLY))
    settings = [["image", "setting", "init_B", "runtime_B", "deploy", "success", "revert", "calls", "total"]]
    gas = [["case", "method", "status"]]
    best = {t: [] for t in TOOLS}
    baseline = None
    for index, ((init, rt), labels) in enumerate(images.items()):
        key = f"v{index:02}"
        print(key, ", ".join(labels), flush=True)
        rows, costs, history = measured_replay(init, rt, report["abi"], strict or index == 0)
        if index == 0:
            gas.extend(rows)
            baseline = history
        assert baseline == history and [row[:3] for row in gas[1:]] == rows, key
        report["images"][key] = dict(creation_sha256=digest(init), runtime_sha256=digest(rt))
        gas[0].append(key)
        for row, price in zip(gas[1:], costs, strict=True):
            row.append(price)
        for label in labels:
            settings.append([key, label, len(init), len(rt), costs[0], *costs[-4:]])
            best[label.split("/")[0]].append(costs)
    report["history_sha256"] = digest(json.dumps(baseline, sort_keys=True).encode())
    minima = [gas[0][:3] + list(TOOLS)]
    for i, row in enumerate(gas[1:]):
        minima.append(row[:3]+[min(v[i] for v in best[t]) for t in TOOLS])
    return {"inputs.json": json.dumps(report, indent=2, sort_keys=True)+"\n",
            "settings.tsv": tsv(settings), "gas.tsv": tsv(gas), "minima.tsv": tsv(minima),
            "requests.json": requests_json(baseline)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, help="verify an existing Fixed package instead of rebuilding")
    parser.add_argument("--compare-package", type=Path,
                        help="compare this second Fixed package with --package on the strict requests")
    parser.add_argument("--output", type=Path, default=OUT,
                        help="results root for --write and --check (uses strict/, call/ or profiles/)")
    parser.add_argument("--call-only", action="store_true", help="remove early static traps from references")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    if args.compare_package:
        if not args.package or args.call_only:
            parser.error("--compare-package requires --package and excludes --call-only")
        out = args.output / "profiles"
        outputs = compare_profiles(args.package.resolve(), args.compare_package.resolve())
        print(outputs["gas.tsv"], end="")
    else:
        out = args.output / ("call" if args.call_only else "strict")
        with TemporaryDirectory() as tmp:
            path = args.package.resolve() if args.package else Path(tmp)/"Token"
            outputs = measure(path, bool(args.package), not args.call_only)
        print(outputs["minima.tsv"], end="")
    for name, text in outputs.items():
        if args.write:
            out.mkdir(exist_ok=True, parents=True)
            (out / name).write_text(text)
        else:
            assert (out / name).read_text() == text, name


if __name__ == "__main__":
    main()
