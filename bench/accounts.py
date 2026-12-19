"""Exercise verified account packages and compare their gas on isolated Cancun transactions.

Install the pinned tools with python3 bench/toolchain.py. Build each account with
python3 scripts/cell.py examples/accounts/NAME.hence first. This measures the very
same images as Certificate.lean. Proof checking belongs to scripts/verify_cell.py.
Run with --candidate-only to skip Solidity and Lithe comparisons. Use --write
to refresh the tracked receipts and --check for a complete live comparison.
--offline [--artifacts artifacts] recomputes the candidate prices and table
without the external tools. It does not regenerate competitor measurements.

Direct Solidity storage uses exactly the address as the key. The mapping
variants are also measured. All use the same getter, uint256 update and
deliberate ordering of overflow guards relative to the storage write.
"""
import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from audit import check_source, fields
from compare import compare
from report import SETTINGS, TOOLS_EXPECTED, snapshot
from run import MAX, chain, check_gas_schedule, execute, hexfile, intrinsic, isolated, toolchain, word

ROOT = toolchain.ROOT
TABLE = toolchain.HERE / "results/accounts.tsv"
SNAPSHOT = TABLE.with_suffix(".json")
READ, UPDATE = "read(address)", "update(uint256)"
IDS = {READ: "a087a87e", UPDATE: "82ab890a"}
MODES = {"SampleAccount": "plain", "CheckedAccount": "checked",
         "SumAccount": "deferred", "MixedAccount": "mixed"}
PROXY = "0x" + "0" * 37 + "777"
LIMIT = 100_000


def raw(n):
    return "0x" + word(n).hex()


def solidity(name, direct):
    mode = MODES[name]
    key = "uint160(who)" if direct else "who"
    owner = "uint160(msg.sender)" if direct else "msg.sender"
    store = "uint256[1<<160]" if direct else "mapping(address => uint256)"
    body = ["if (y == 0) revert();"] if mode == "mixed" else []
    body.append("uint256 x = totals[" + owner + "];")
    if mode == "plain":
        body.append("unchecked { n = (x & y) + ((x ^ y) >> 1); }")
    else:
        if mode == "mixed":
            body.append("x = x / y;")
        body.append("unchecked { n = x + y; }")
    if mode == "checked":
        body.append("if (n < x) revert();")
    body.append(f"totals[{owner}] = n;")
    if mode in ("mixed", "deferred"):
        body.append("if (n < x) revert();")
    update = "\n        ".join(body)
    return f"""// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.10.0;
contract {name} {{
    {store} private totals;
    function read(address who) external view returns (uint256) {{ return totals[{key}]; }}
    function update(uint256 y) external returns (uint256 n) {{
        {update}
    }}
}}
"""


def lithe(name):
    mode = MODES[name]
    guard = "if n < x then { const reason : bytes := 0x; forward reason; }"
    raises = "" if mode == "plain" else " raises forwarded"
    body = ["const user : address := Evm.sender();"]
    if mode == "mixed":
        body.extend(["if y = 0 then { const reason : bytes := 0x; forward reason; }",
                     "const x : uint := storage.totals[user] / y;"])
    else:
        body.append("const x : uint := storage.totals[user];")
    inputs = "x & y, (x ^ y) >> 1" if mode == "plain" else "x, y"
    body.append(f"const n : uint := Uint.wrappingAdd({inputs});")
    if mode == "checked":
        body.append(guard)
    body.append("storage.totals[user] := n;")
    if mode in ("mixed", "deferred"):
        body.append(guard)
    update = "\n  ".join(body)
    return f"""import "std/evm";
import "std/uint";
storage is record {{ totals : map(address, uint); }}
deploy() is {{}}
external view function read(const who : address) : uint is storage.totals[who]
external function update(const y : uint) : uint{raises} is {{
  {update}
}} with n
"""


def builds(name):
    # Reuse the pinned run counts, optimizer settings and metadata policy.
    with TemporaryDirectory() as folder:
        (Path(folder) / f"{name}.lithe").write_text(lithe(name))
        for direct in (True, False):
            (Path(folder) / f"{name}.sol").write_text(solidity(name, direct))
            for label, result in toolchain.builds(name, Path(folder)):
                if direct and label.startswith("lithe/"):
                    continue
                yield ("direct/" if direct else "mapping/") + label, result


def package(name, root, examples):
    folder = root / name
    source = (examples / "accounts" / f"{name}.hence").read_bytes()
    proof = (folder / "Certificate.lean").read_text()
    check_source(name, proof, source)
    init, rt, inline = (hexfile(folder / f"{stem}.hex") for stem in ("creation", "runtime", "inline"))
    for stem, code in (("init", init), ("rt", rt), ("fragment", inline)):
        literal = fields(proof, rf"^def {stem} : Bytes := (\[[0-9, ]+\])$")
        assert bytes(json.loads(literal)) == code, (name, stem)
    uint, addr = ({"type": ty, "name": ""} for ty in ("uint256", "address"))
    assert json.loads((folder / "abi.json").read_text()) == [
        {"type": "function", "name": method, "stateMutability": mode, "inputs": [arg], "outputs": [uint]}
        for method, mode, arg in (("read", "view", addr), ("update", "nonpayable", uint))]
    meter = json.loads((folder / "meter.json").read_text())
    if MODES[name] == "mixed":
        assert meter["layout"] in ("account-fused", "account-early")
    else:
        assert meter["layout"] == "account-" + MODES[name]
    assert IDS == {READ: f"{meter['readSelector']:08x}", UPDATE: f"{meter['updateSelector']:08x}"}
    base = 32000 + intrinsic(init) + 2 * ((len(init) + 31) // 32)
    deploy = base + meter["creationFrame"] + 200 * len(rt)
    assert base == meter["creationIntrinsic"] and meter["deployment"] == deploy
    assert f"(readSelector := {meter['readSelector']}) (updateSelector := {meter['updateSelector']})" in proof
    manifest = root / "manifest.json"
    if manifest.is_file():
        info = json.loads(manifest.read_text())["images"][name]
        assert info["source"] == f"examples/accounts/{name}.hence"
        for label in ("meter", "abi"):
            assert info[label] == f"{name}/{label}.json"
        for stem, code in (("creation", init), ("runtime", rt), ("inline", inline)):
            assert info[stem] == {"bytes": len(code), "file": f"{name}/{stem}.hex",
                                  "sha256": hashlib.sha256(code).hexdigest()}
    profile, kind = {
        "plain": ("Certified true", "InlinePlain"), "checked": ("Certified false", "Inline"),
        "mixed": ("Early.Certified " + ("true" if meter["layout"] == "account-fused" else "false"),
                  "Proof.Account.Early.InlineInput"),
        "deferred": ("Deferred.Certified false", "InlineLast false"),
    }[MODES[name]]
    assert f"theorem inlined : {kind} method fragment {meter['inlineGas']} {meter['inlinePeak']} where" in proof
    assert f"(boot rt {meter['creationFrame']} i).settle gas" in proof
    assert (f"theorem certified : Proof.Account.{profile} Examples.{name} init rt\n"
            f"    {base} {deploy} {meter['inlineGas']} :=") in proof
    return init, rt, meter


def next_value(mode, x, y):
    if mode == "plain":
        return (x + y) // 2
    if mode == "mixed":
        return None if not y else y + x // y
    return x + y


def oracle(mode, sender, data, value, users, read, update, static=False):
    """The unbounded Nat model. A static write faults before ABI narrowing."""
    if value or len(data) < 36:
        return "revert", None
    arg = int.from_bytes(data[4:36], "big")
    if data[:4] == read and arg < 1 << 160:
        return "return", users.get(arg, 0)
    if data[:4] != update:
        return "revert", None
    n = next_value(mode, users.get(sender, 0), arg)
    if n is None or (mode == "checked" and n > MAX):
        return "revert", None
    if static:
        return "staticViolation", None
    return ("return", n) if n <= MAX else ("revert", None)


def charge(mode, x, data, value, update, meter, result, warm=False):
    """Frame charge, minimum gas and pre-cap refund. Mirrors Account.Receipt."""
    load = 100 if warm else 2100
    status, output = result
    fused = meter["layout"] == "account-fused"
    if value or data[:4] != update or len(data) < 36:
        short = 77 if fused else 68
        used = 106 + load if status == "return" else short if data[:4] == update else 99
        return used, used, 0
    y = int.from_bytes(data[4:36], "big")
    n = next_value(mode, x, y)
    late = mode in ("mixed", "deferred")
    if n is None:
        assert mode == "mixed"
        cost = 77 if fused else 81
        return cost, cost, 0
    pre = load + meter["inlineGas"] + {"mixed": 79 if fused else 87, "checked": 83}.get(mode, 70)
    if mode == "checked" and n > MAX:
        return pre, pre, 0
    if status == "staticViolation":
        return LIMIT, LIMIT, 0
    after = n & MAX
    fee = 100 if x == after else 2900 if x else 20_000
    tail = (18 if n > MAX else 26) if late else 13
    return pre + fee + tail, pre + max(2301, fee + tail), (4800 if x and output == 0 else 0)


def cases(owners, read, update):
    a, b, c, d = owners
    for index, who in enumerate((0, a, (1 << 160) - 1)):
        yield f"initial{index}", b, read + word(who), 0
    # Every state here is reached by a real call. Same account on either
    # side of the overflow boundary, distinct callers and cross-owner reads.
    for i, (sender, y) in enumerate(((a, MAX), (b, 2), (a, MAX), (c, 1), (a, 1),
                                     (b, 0), (d, 0), (b, 7), (c, MAX), (d, MAX - 1),
                                     (d, 1), (c, 2), (a, 0), (b, 99))):
        yield f"update{i}", sender, update + word(y), 0
        yield f"peer{i}", a if sender != a else b, read + word(sender), 0
    yield "tails", a, read + word(b) + b"\xff\x01", 0
    yield "tailUpdate", b, update + word(7) + b"\xff", 0
    yield "dirty", a, read + word((1 << 160) | b), 0
    yield "maxWord", a, read + word(MAX), 0
    yield "unknown", c, bytes(36), 0
    for label, data in (("read", read + word(b)), ("update", update + word(7))):
        yield label + "Value", a, data, 1
        for n in range(36):
            yield label + f"Short{n}", b, data[:n], 0


def forwarded(rpc, tx, contract, data, static):
    # The forwarder gets its own account. Its code alone is installed as
    # a fixture, all mutations of the benchmark target use ordinary calls.
    helper = ("0x365f5f375f5f365f" + ("" if static else "5f") + "73" + contract[2:]
              + f"62{LIMIT:06x}" + ("fa" if static else "f1") + "5000")
    rpc.call("anvil_setCode", PROXY, helper)
    payload = "0x" + data.hex()
    receipt = rpc.send(dict(tx, to=PROXY, data=payload))
    assert receipt["status"] == "0x1" and not receipt["logs"]
    trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
    child, = trace["calls"]
    assert child["type"] == ("STATICCALL" if static else "CALL") and not child.get("calls")
    assert child["from"] == PROXY and child["to"] == contract and child["input"] == payload
    assert int(child["gas"], 16) == LIMIT
    status = {None: "return", "execution reverted": "revert",
              "StateChangeDuringStaticCall": "staticViolation"}[child.get("error")]
    returned = child.get("output", "0x")
    assert len(returned) == (66 if status == "return" else 2)
    return (status, None if returned == "0x" else int(returned, 16)), int(child["gasUsed"], 16)


def address(owner):
    return f"0x{owner:040x}"


def verify_state(rpc, tx, owners, users, read, direct, label):
    # Independent public queries on every touched account, after every tx.
    checks = []
    for who in (*owners, int(PROXY, 16), 0, (1 << 160) - 1):
        expected = raw(users.get(who, 0))
        checks.append(("eth_call", [dict(tx, data="0x" + (read + word(who)).hex()), "latest"], expected))
        if direct:
            checks.append(("eth_getStorageAt", [tx["to"], raw(who), "latest"], expected))
    if direct:
        checks.append(("eth_getStorageAt", [tx["to"], raw(1 << 160), "latest"], raw(0)))
    rpc.check(checks, label)


def admission(rpc, tx, read, update, meter, mode, sender):
    """Warm/cold minimum successful and reverting budgets, never editing storage."""
    owner = address(sender)
    contract = tx["to"]
    rows = {}
    noop = (3, 2) if mode == "mixed" else (7, 3) if mode == "plain" else (7, 0)
    fixtures = [("read", 7, None), ("create", None, 2), ("replace", 3, 7),
                ("noop", *noop), ("maximum", MAX, MAX)]
    if mode == "plain":
        fixtures.append(("clear", 2, 0))
    if mode == "mixed":
        fixtures.append(("divideZero", MAX, 0))
    # Snapshots reset the unused fifth sender to nonce zero at each fixture.
    # Pass explicit nonces so the node cannot reuse a pending nonce after revert.
    tx = {**tx, "from": owner}

    def check(x):
        assert rpc.call("eth_getStorageAt", contract, raw(sender), "latest") == raw(x)
        assert rpc.query(dict(tx, data="0x" + (read + word(sender)).hex())) == (True, raw(x))

    for label, seed, y in fixtures:
        with isolated(rpc) if rpc else nullcontext():
            x = 0 if seed is None else next_value(mode, 0, seed)
            if rpc:
                check(0)
                if seed is not None:
                    execute(rpc, dict(tx, data="0x" + (update + word(seed)).hex(), nonce="0x0"), (True, raw(x)))
                    check(x)
            data = read + word(sender) if y is None else update + word(y)
            result = oracle(mode, sender, data, 0, {sender: x}, read, update)
            n = result[1]
            for warm in (False, True):
                frame, need, refund = charge(mode, x, data, 0, update, meter, result, warm)
                entry = intrinsic(data) + (4300 if warm else 0)
                gross = entry + frame
                reason = "out of gas" if need == frame else "out of gas: not enough gas for reentrancy sentry"
                rows[("warm." if warm else "cold.") + label] = {
                    "minimum": need, "charge": frame, "refund": min(refund, gross // 5),
                    "result": list(result), "oneLess": reason}
                if not rpc:
                    continue
                with isolated(rpc):
                    access = [{"address": contract, "storageKeys": [raw(sender)]}] if warm else []
                    request = dict(tx, data="0x" + data.hex(), accessList=access)
                    nonce = int(seed is not None)
                    short = rpc.send(dict(request, gas=hex(entry + need - 1), nonce=hex(nonce)))
                    assert short["status"] == "0x0" and not short["logs"]
                    assert int(short["gasUsed"], 16) == entry + need - 1
                    trace = rpc.call("debug_traceTransaction", short["transactionHash"], {"tracer": "callTracer"})
                    assert trace["error"] == reason and not trace.get("calls"), trace
                    check(x)
                    enough = execute(rpc, dict(request, gas=hex(entry + need), nonce=hex(nonce + 1)),
                                     (False, "0x") if n is None else (True, raw(n)))
                    assert int(enough["gasUsed"], 16) == gross - min(refund, gross // 5)
                    check(x if n is None else n)
    return rows


def measure(rpc, name, init, code, accounts, direct, meter=None):
    """With no node replay the mathematical candidate cost and outcome of every case."""
    *owners, spare = accounts
    tx = {"from": address(owners[0]), "gas": hex(1_000_000)}
    read, update = (bytes.fromhex(IDS[key]) for key in (READ, UPDATE))
    mode = MODES[name]
    users, forwarded_gas = {}, {}
    calls = {"read": {}, "write": {}, "revert": {}}
    if rpc:
        launch = dict(tx, data="0x" + init.hex())
        failed = execute(rpc, dict(launch, value="0x1"), (False, "0x"))
        receipt = execute(rpc, launch, (True, "0x" + code.hex()))
        contract, deploy = receipt["contractAddress"], int(receipt["gasUsed"], 16)
        assert rpc.call("eth_getCode", contract, "latest") == "0x" + code.hex()
        tx["to"] = contract
        rejected = int(failed["gasUsed"], 16)
        verify_state(rpc, tx, owners, users, read, direct, "initial")
    else:
        assert meter is not None
        tx["to"] = None
        deploy, rejected = meter["deployment"], meter["creationIntrinsic"] + 20
    if meter:
        assert (deploy, rejected) == (meter["deployment"], meter["creationIntrinsic"] + 20)
    for label, sender, data, value in cases(owners, read, update):
        expected = oracle(mode, sender, data, value, users, read, update)
        status, n = expected
        if meter:
            frame, _, refund = charge(mode, users.get(sender, 0), data, value, update, meter, expected)
            gross = intrinsic(data) + frame
            used = gross - min(refund, gross // 5)
        if rpc:
            request = dict(tx, data="0x" + data.hex(), value=hex(value), **{"from": address(sender)})
            receipt = execute(rpc, request, (False, "0x") if n is None else (True, raw(n)))
            billed = int(receipt["gasUsed"], 16)
            if meter:
                assert billed == used, (name, label, used, billed)
            used = billed
        group = "revert" if status == "revert" else "read" if data[:4] == read else "write"
        if group == "write":
            users[sender] = n
        calls[group][label] = used
        if rpc:
            verify_state(rpc, tx, owners, users, read, direct, label)

    # The proxy must be identified as sender, not the EOA that called
    # the proxy. Each STATICCALL immediately precedes its matching CALL.
    caller = int(PROXY, 16)
    for step, data in enumerate((read + word(owners[0]), update + word(MAX), update + word(MAX),
                                 update + word(1), update + word(0), read + word(caller))):
        for static in (True, False):
            label = f"{step}." + ("static" if static else "mutable")
            expected = oracle(mode, caller, data, 0, users, read, update, static)
            if meter:
                used = charge(mode, users.get(caller, 0), data, 0, update, meter, expected)[0]
            if rpc:
                actual, billed = forwarded(rpc, tx, contract, data, static)
                assert actual == expected, (name, label, actual, expected)
                if meter:
                    assert used == billed, (name, label, used, billed)
                used = billed
            if not static and data[:4] == update and expected[0] == "return":
                users[caller] = expected[1]
            forwarded_gas[label] = used
            if rpc:
                verify_state(rpc, tx, owners, users, read, direct, label)
    limits = admission(rpc, tx, read, update, meter, mode, spare) if meter else {}
    return {"admission": limits, "creation_bytes": len(init), "runtime_bytes": len(code), "deploy": deploy,
            "creation_sha256": hashlib.sha256(init).hexdigest(),
            "runtime_sha256": hashlib.sha256(code).hexdigest(),
            "deploy_with_value": rejected,
            "calls": calls, "totals": {k: sum(d.values()) for k, d in calls.items()},
            "forwarded_frame_gas": forwarded_gas}


def variants(name, init, code, ids, candidate_only):
    images = {(init, code): ["candidate"]}
    if not candidate_only:
        for setting, (deploy, runtime, selectors) in builds(name):
            assert selectors == ids, (setting, selectors)
            key = (bytes.fromhex(deploy), bytes.fromhex(runtime))
            images.setdefault(key, []).append(setting)
    return images


def measure_all(rpc, name, init, code, accounts, meter, candidate_only=False, require_win=False):
    rows = []
    print(f"{name:31} {'init':>5} {'code':>5} {'deploy':>7} {'read':>7} {'write':>7} {'revert':>8}")
    for (deploy, runtime), labels in variants(name, init, code, IDS, candidate_only).items():
        try:
            direct = "candidate" in labels or any(s.startswith("direct/") for s in labels)
            with isolated(rpc):
                row = measure(rpc, name, deploy, runtime, accounts, direct, meter if "candidate" in labels else None)
        except Exception as exc:
            raise RuntimeError(f"Measurement failed for {name} {labels}") from exc
        totals = row["totals"]
        print(f"{labels[0]:31} {len(deploy):5} {len(runtime):5} {row['deploy']:7} "
              f"{totals['read']:7} {totals['write']:7} {totals['revert']:8}", flush=True)
        rows.append({"settings": labels, **row})
    if not candidate_only:
        compare(rows, require_call_win=require_win)
    return rows


def table(results):
    # Per call wins use the cheapest of all settings for that individual
    # call. Each compiler column uses a single configuration per metric.
    columns = ("direct/solc", "direct/solar", "mapping/solc", "mapping/solar", "mapping/lithe")
    lines = [["contract", "metric", "n", "wins", "ties", "candidate", *columns, "runtime_sha256"]]
    for name, entries in results.items():
        candidate = entries[0]
        groups = {prefix: [row for row in entries if any(
            s.startswith(prefix + "/") for s in row["settings"])] for prefix in columns}
        for metric in ("creation_bytes", "runtime_bytes", "deploy", "read", "write", "revert"):
            def values(row):
                if metric in row["calls"]:
                    return [row["calls"][metric][k] for k in candidate["calls"][metric]]
                return [row[metric]]
            best = [min(map(sum, map(values, group))) for group in groups.values()]
            costs = values(candidate)
            peers = [values(row) for group in groups.values() for row in group]
            gaps = [n - min(cost[i] for cost in peers) for i, n in enumerate(costs)]
            lines.append([name, metric, len(costs), sum(n < 0 for n in gaps), gaps.count(0),
                          sum(costs), *best, candidate["runtime_sha256"]])
    return "".join("\t".join(map(str, line)) + "\n" for line in lines)


def sources(name, artifacts, examples):
    folder = artifacts / name
    contracts = {"direct.sol": solidity(name, True), "mapping.sol": solidity(name, False),
                 "mapping.lithe": lithe(name), "contract.hence": (examples / "accounts" / f"{name}.hence").read_text()}
    result = {label: hashlib.sha256(text.encode()).hexdigest() for label, text in contracts.items()}
    for file in ("inline.hex", "meter.json", "abi.json"):
        result[file] = hashlib.sha256((folder / file).read_bytes()).hexdigest()
    return result


def receipts(results):
    # Group labels appear once per benchmark. Retain every gas reading,
    # including the 72 separate short-calldata measurements on each image.
    reports = {}
    for name, rows in results.items():
        keys = {group: list(items) for group, items in rows[0]["calls"].items()}
        reports[name] = {"cases": keys, "rows": [
            {**row, "calls": {k: [row["calls"][k][label] for label in labels] for k, labels in keys.items()}}
            for row in rows]}
    return reports


def replay(args, report):
    assert report["tools"] == TOOLS_EXPECTED and report["fork"] == "cancun"
    assert report["selectors"] == IDS and list(report["results"]) == list(MODES)
    accounts = [int(x, 16) for x in report["accounts"]]
    assert len(set(accounts)) == len(accounts) == 5 and all(0 < x < 2**160 for x in accounts)
    assert int(PROXY, 16) not in accounts
    labels = {"candidate"} | {"mapping/" + setting for setting in SETTINGS} | {
        "direct/" + setting for setting in SETTINGS if not setting.startswith("lithe/")}
    results = {}
    for name in MODES:
        init, code, meter = package(name, args.artifacts, args.examples)
        assert report["sources"][name] == sources(name, args.artifacts, args.examples)
        expected = measure(None, name, init, code, accounts, True, meter)
        entry = report["results"][name]
        assert entry["cases"] == {k: list(calls) for k, calls in expected["calls"].items()}
        rows = []
        for row in entry["rows"]:
            calls = {k: dict(zip(entry["cases"][k], values, strict=True)) for k, values in row["calls"].items()}
            rows.append({**row, "calls": calls})
        assert rows[0] == {"settings": ["candidate"], **expected}, name
        assert all(row["settings"] for row in rows)
        assert sorted(s for row in rows for s in row["settings"]) == sorted(labels)
        print(name)
        compare(rows, require_call_win=args.require_win)
        results[name] = rows
    return table(results)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--artifacts", type=Path, default=ROOT / ".work")
    cli.add_argument("--examples", type=Path, default=ROOT / "examples")
    cli.add_argument("--output", type=Path, default=ROOT / ".work/accounts.json")
    cli.add_argument("--require-win", action="store_true",
                     help="require cheaper deployment and every successful direct call")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--candidate-only", action="store_true")
    mode.add_argument("--offline", action="store_true", help="check measured gas against local packages")
    mode.add_argument("--write", action="store_true", help="update bench/results/accounts.tsv")
    mode.add_argument("--check", action="store_true", help="compare against bench/results/accounts.tsv")
    args = cli.parse_args()
    if args.offline:
        if replay(args, json.loads(SNAPSHOT.read_text())) != TABLE.read_text():
            raise SystemExit(f"Measurement mismatch in {TABLE}")
        return
    if args.candidate_only:
        if args.require_win:
            cli.error("--require-win needs comparator runs")
        toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
        os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
        versions = {"anvil": toolchain.TOOLS["anvil"][0]}
    else:
        versions = toolchain.activate()
    results = {}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        assert IDS == {method: rpc.keccak(method.encode())[2:10] for method in (READ, UPDATE)}
        owners = rpc.call("eth_accounts")[:5]
        accounts = [int(x, 16) for x in owners]
        for name in MODES:
            init, code, meter = package(name, args.artifacts, args.examples)
            results[name] = measure_all(rpc, name, init, code, accounts, meter, args.candidate_only, args.require_win)
    report = {"tools": versions, "fork": "cancun", "selectors": IDS, "accounts": owners,
              "sources": {name: sources(name, args.artifacts, args.examples) for name in MODES},
              "results": results}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    if args.write or args.check:
        report["results"] = receipts(results)
        data = replay(args, report)
        if args.write:
            SNAPSHOT.write_text(snapshot(report))
            TABLE.write_text(data)
        elif data != TABLE.read_text() or json.loads(SNAPSHOT.read_text()) != report:
            raise SystemExit(f"Measurement mismatch in {TABLE} or {SNAPSHOT}")


if __name__ == "__main__":
    main()
