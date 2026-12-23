"""Replay the frozen Auto holdouts on the pinned Cancun Anvil.

Run python3 -B scripts/test_auto_holdouts.py --packages DIR [DIR ...]
after building and verifying each selected source in tests/auto/holdout-* into a package
named for the source stem under one of the directories. Repeat --case NAME to
select a subset. Use --parse-only to check the fixtures without any builds.
Pass --third for the JSON histories, paths, typed errors and logs of holdout-3.

Each Markdown table starts from deployment. In the Result column '-' and 'ok'
mean empty success. In a balance column '—' repeats the preceding value.
"""
import argparse
from dataclasses import dataclass
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "bench"))
from run import MAX, chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word
from scenario import signature

# Pin the original manifests as well as checking every file they identify.
MANIFESTS = {
    "holdout-1": "f5448737f34838c82a476ba9809869dcc49d503a7fa4d50d29a76828e6822bc5",
    "holdout-2": "a29489ee21875f58fe25b001cac5e294e2f8e2a7e35b5e64b25605662dc02ee9",
    "holdout-3": "56b2ca7bbe9f896f36ab671cd4b57dd59ba2a28dccb535d1a665b1e0767a4c26",
}


@dataclass(frozen=True)
class Row:
    call: str
    sender: str
    method: str
    args: tuple
    result: str
    state: tuple
    event: tuple = ()
    error: tuple = ()

    @property
    def output(self):
        return "0x" if self.result in ("-", "ok", "revert") else encoded(uint(self.result))


def fixtures(third):
    hashes, sources = {}, {}
    for suite, digest in MANIFESTS.items():
        if (suite == "holdout-3") != third:
            continue
        folder = ROOT / "tests/auto" / suite
        manifest = (folder / "SHA256SUMS").read_bytes()
        assert sha256(manifest).hexdigest() == digest, f"changed {suite} manifest"
        files, hashes[suite] = {}, {}
        for line in manifest.decode().splitlines():
            expected, filename = line.split()
            files[filename] = (folder / filename).read_bytes()
            assert sha256(files[filename]).hexdigest() == expected, f"changed {suite}/{filename}"
            hashes[suite][filename] = expected
        if third:
            for filename in files:
                if filename.endswith(".hence"):
                    name = Path(filename).stem
                    case = json.loads(files[f"{name}/scenarios.json"])
                    paths = json.loads(files[f"{name}/paths.json"])
                    sources[name] = hashes[suite][filename], (case, paths)
            continue
        sections = {s.splitlines()[0]: s for s in files.pop("README.md").decode().split("\n## ")[1:]}
        for filename in files:
            name = Path(filename).stem
            assert name not in sources, name
            sources[name] = (hashes[suite][filename], sections[name])
    return hashes, sources


def uint(token):
    if token == "M":
        return MAX
    assert re.fullmatch("[0-9]+", token) and int(token) <= MAX, token
    return int(token)


def parse_table(block, widths, abi):
    header, divider, *lines = block.splitlines()
    assert header in ("| Sender and call | Result | Totals | A | B |", "| Call | Result | Pool | A | B |")
    assert divider == "|---|---|---|---|---|" and len(lines) > 1
    rows = []
    for line in lines:
        assert line.startswith("|") and line.endswith("|"), line
        call, result, *cells = (s.strip() for s in line[1:-1].split("|"))
        state = []
        for i, (cell, width) in enumerate(zip(cells, widths, strict=True)):
            if cell == "—":
                assert rows, "missing deployment state"
                values = rows[-1].state[i]
            else:
                values = tuple(map(uint, cell.split(",")))
            assert len(values) == width, line
            state.append(values)
        if not rows:
            assert (call, result) in (("A deploy", "deployed"), ("Deploy", "success")), line
            rows.append(Row(call, "A", "", (), result, tuple(state)))
            continue

        match = re.fullmatch(r"([AB])[ .](\w+)\(([^)]*)\)", call)
        assert match, line
        sender, method, raw = match.groups()
        args = tuple(arg if arg in ("A", "B") else uint(arg) for arg in raw.split(","))
        types = ["address" if isinstance(arg, str) else "uint256" for arg in args]
        sig = method + "(" + ",".join(types) + ")"
        row = Row(call, sender, sig, args, result, tuple(state))
        if result == "revert":
            assert row.state == rows[-1].state, line
        else:
            spec = ("nonpayable", () if row.output == "0x" else ("uint256",))
            known = abi.setdefault(sig, spec)
            assert known == spec, line
        rows.append(row)
    return rows


def parse(section):
    line = next(s for s in section.splitlines() if s.startswith(("Totals are ", "The pool tuple is ")))
    totals, account = (tuple(group.split(", ")) for group in re.findall(r"`([^`]+)`", line))
    assert all(re.fullmatch(r"\w+\(\)", x) for x in totals)
    assert all(re.fullmatch(r"\w+\(address\)", x) for x in account)
    abi = {sig: ("view", ("uint256",)) for sig in totals + account}
    widths = (len(totals), len(account), len(account))
    tables = [parse_table(b, widths, abi) for b in section.strip().split("\n\n") if b.startswith("| ")]
    assert tables and sum(len(t) + 1 for t in tables) == section.count("\n| ")
    assert all(row.method in abi for table in tables for row in table[1:])
    return totals, account, abi, tables


IDENT = r"[a-zA-Z_][a-zA-Z_0-9]*"


def unsigned(n, bits=256):
    assert type(n) is int and 0 <= n < (1 << bits), f"expected unsigned {bits}-bit integer"
    return n


def static_signature(name, args, *, legacy_address=False):
    """Validate ABI arguments and normalize the UInt shorthand."""
    if "(" in name:
        name, _, tail = name.partition("(")
        assert tail.endswith(")")
        types = tail[:-1].split(",") if tail != ")" else []
    else:
        types = ["address"] if legacy_address else ["uint256"] * len(args)
    assert re.fullmatch(IDENT, name) and len(types) == len(args)
    for kind, value in zip(types, args):
        assert kind in ("address", "uint256", "bool")
        unsigned(value, {"address": 160, "uint256": 256, "bool": 1}[kind])
    return name + "(" + ",".join(types) + ")"


def payload_signature(payload):
    name, *args = payload
    # The original third pair used bare names for its two caller errors.
    return static_signature(name, args, legacy_address=name in ("ClerkOnly", "AgentOnly"))


def parse_histories(case, paths):
    """Translate frozen JSON into the same rows as the earlier Markdown tables."""
    assert set(case) == {"creator", "views", "initial", "histories"}
    assert set(paths) == {"creator", "constructor", "paths"} and paths["constructor"] == []
    assert unsigned(paths["creator"], 160) == unsigned(case["creator"], 160)
    assert isinstance(case["views"], list) and case["views"] and all(re.fullmatch(IDENT, n) for n in case["views"])
    views = tuple(f"{view}()" for view in case["views"])
    abi = {sig: ("view", ("uint256",)) for sig in views}
    assert len(abi) == len(views) and isinstance(case["histories"], dict) and case["histories"]
    tables = []

    def state(values):
        assert isinstance(values, list) and len(values) == len(views)
        return tuple(map(unsigned, values)), (), ()

    creator = f"0x{case['creator']:040x}"
    for history, entries in case["histories"].items():
        assert isinstance(entries, list) and entries
        rows = [Row(history, creator, "", (), "deployed", state(case["initial"]))]
        for i, item in enumerate(entries, 1):
            assert {"method", "args", "state"} <= item.keys() <= {
                "method", "args", "state", "sender", "return", "error", "event"}
            assert isinstance(item["args"], list)
            for key in ("event", "error"):
                if key in item:
                    assert isinstance(item[key], list)
                    if item[key]:
                        payload_signature(item[key])
                    else:
                        assert key == "error"
            if "return" in item:
                unsigned(item["return"])
            sender = f"0x{unsigned(item.get('sender', case['creator']), 160):040x}"
            args = tuple(item["args"])
            sig = static_signature(item["method"], args)
            result = "revert" if "error" in item else str(item.get("return", "ok"))
            label = f"{history}/{i} {sig}"
            row = Row(label, sender, sig, args, result, state(item["state"]),
                      tuple(item.get("event", ())), tuple(item.get("error", ())))
            if result == "revert":
                assert not row.event and "return" not in item and row.state == rows[-1].state, label
            else:
                spec = ("view" if sig in views else "nonpayable",
                        ("uint256",) if "return" in item else ())
                assert abi.setdefault(sig, spec) == spec, label
            rows.append(row)
        tables.append(rows)
    assert all(row.method in abi for table in tables for row in table[1:])
    methods = {sig.partition("(")[0]: sig for sig in abi}
    assert isinstance(paths["paths"], dict) and len(methods) == len(abi) and paths["paths"].keys() == methods.keys()
    for name, seq in paths["paths"].items():
        assert isinstance(seq, list) and 1 <= len(seq) <= 32 and seq[-1][0] == name
        for call in seq:
            assert isinstance(call, list) and len(call) == 3 and call[0] in methods
            unsigned(call[1], 160)
            assert isinstance(call[2], list)
            static_signature(methods[call[0]], call[2])
    return views, (), abi, tables


def selectors(rpc, package, expected, tables):
    actual = {}
    extras = {(kind, payload_signature(payload)) for table in tables for row in table
              for kind, payload in (("event", row.event), ("error", row.error)) if payload}
    abi = json.loads((package / "abi.json").read_bytes())
    assert sum(item["type"] == "constructor" for item in abi) <= 1
    for item in abi:
        if item["type"] == "constructor":
            assert item["inputs"] == [] and item["stateMutability"] == "nonpayable"
            continue
        if item["type"] in ("event", "error"):
            extras.remove((item["type"], signature(item)))
            if item["type"] == "event":
                assert not item.get("anonymous") and not any(a["indexed"] for a in item["inputs"])
            continue
        assert item["type"] == "function" and signature(item) not in actual
        actual[signature(item)] = item["stateMutability"], tuple(o["type"] for o in item["outputs"])
    assert not extras and actual == expected, (extras, actual, expected)
    return {sig: rpc.keccak(sig.encode())[:10] for sig in expected}


def storage(rpc, address, runtime):
    dump = bytes.fromhex(rpc.call("anvil_dumpState")[2:])
    entry = json.loads(gzip.decompress(dump))["accounts"][address]
    assert entry["code"] == runtime and entry["nonce"] == 1 and int(entry["balance"], 16) == 0
    # Anvil can cache a zero word after reading a previously absent slot.
    return {int(k, 16): int(v, 16) for k, v in entry["storage"].items() if int(v, 16)}


def encoded(value):
    return "0x" + word(value).hex()


def replay(rpc, rows, create, runtime, tags, totals, account):
    fixed_senders = rows[0].sender.startswith("0x")
    if not fixed_senders:
        users = dict(zip(("A", "B", "C"), rpc.call("eth_accounts")[:3], strict=True))
        users.update(zero="0x" + "00" * 20, max="0x" + "ff" * 20)
    else:
        # JSON histories specify exact callers, including the creator.
        users = {row.sender: row.sender for row in rows}
        for sender in users:
            rpc.call("anvil_setBalance", sender, hex(10**21))
            rpc.call("anvil_impersonateAccount", sender)
    gas = dict(deploy=0, success=0, revert=0)
    steps, reads, slots, probes = [], 0, {}, set()

    def address_words(sig):
        return {(sig, i) for i, kind in enumerate(sig.partition("(")[2][:-1].split(",")) if kind == "address"}

    def noncanonical(tx, sig):
        # Mutate each address argument in a state where the canonical call succeeds.
        for _, i in address_words(sig) - probes:
            data = bytes.fromhex(tx["data"][2:])
            pos = 4 + 32 * i
            for bit in (160, 255):
                dirty = word(int.from_bytes(data[pos:pos + 32], "big") | (1 << bit))
                altered = data[:pos] + dirty + data[pos + 32:]
                assert rpc.query(dict(tx, data="0x" + altered.hex())) == (False, "0x"), sig
            probes.add((sig, i))

    for row in rows:
        tx = {"from": users[row.sender], "gas": hex(12_000_000)}
        if not row.method:
            kind = "deploy"
            receipt = execute(rpc, dict(tx, data="0x" + create.hex()), (True, runtime))
            address = receipt["contractAddress"]
            assert rpc.call("eth_getCode", address, "latest") == runtime
        else:
            kind = "revert" if row.result == "revert" else "success"
            args = (int(users[arg], 16) if isinstance(arg, str) else arg for arg in row.args)
            tx.update(to=address, data=tags[row.method] + "".join(word(n).hex() for n in args))
            if kind == "success":
                noncanonical(tx, row.method)
            output = row.output
            if row.error:
                selector = rpc.keccak(payload_signature(row.error).encode())[:10]
                output = selector + "".join(word(n).hex() for n in row.error[1:])
            logs = []
            if row.event:
                topic = rpc.keccak(payload_signature(row.event).encode())
                data = "0x" + "".join(word(n).hex() for n in row.event[1:])
                logs.append(dict(address=address, topics=[topic], data=data))
            receipt = execute(rpc, tx, (kind == "success", output), logs=logs)

        after = storage(rpc, address, runtime)
        changed = sum(slots.get(k) != after.get(k) for k in slots.keys() | after.keys())
        if kind == "revert" or row.method in totals:
            assert slots == after, (row.call, slots, after)
        elif kind == "success":
            assert changed > 0, row.call
        slots = after

        pool, a, b = row.state
        queries = [("eth_call", [{"to": address, "data": tags[sig]}, "latest"], encoded(n))
                   for sig, n in zip(totals, pool, strict=True)]
        for label, who in users.items():
            values = {"A": a, "B": b}.get(label, (0,) * len(account))
            for sig, n in zip(account, values, strict=True):
                view = {"to": address, "data": tags[sig] + word(int(who, 16)).hex()}
                noncanonical(view, sig)
                queries.append(("eth_call", [view, "latest"], encoded(n)))
        rpc.check(queries, row.call)
        reads += len(queries)
        paid = int(receipt["gasUsed"], 16)
        gas[kind] += paid
        steps.append(dict(call=row.call, outcome=kind, result=row.result, gas=paid, changedSlots=changed))
        if fixed_senders and row.method:
            steps[-1].update(sender=tx["from"], input=tx["data"], output=output, logs=chain.logs(receipt),
                             state=pool, transaction=receipt["transactionHash"])
    exercised = {r.method for r in rows if r.method and r.result != "revert"} if fixed_senders else tags
    assert probes == {probe for sig in exercised for probe in address_words(sig)}
    return dict(contract=address, addresses=users, steps=steps, gas=gas,
                getterChecks=reads, invalidAddressChecks=2 * len(probes))


def run_case(rpc, package, parsed, source_hash):
    totals, account, abi, tables = parsed
    assert sha256((package / "source.hence").read_bytes()).hexdigest() == source_hash, package
    create, code = (hexfile(package / f"{stem}.hex") for stem in ("creation", "runtime"))
    tags = selectors(rpc, package, abi, tables)
    traces = []
    for rows in tables:
        with isolated(rpc):
            traces.append(replay(rpc, rows, create, "0x" + code.hex(), tags, totals, account))
    return dict(creationBytes=len(create), runtimeBytes=len(code), traces=traces,
                creationSHA256=sha256(create).hexdigest(), runtimeSHA256=sha256(code).hexdigest(),
                gas={k: sum(t["gas"][k] for t in traces) for k in traces[0]["gas"]},
                getterChecks=sum(t["getterChecks"] for t in traces),
                invalidAddressChecks=sum(t["invalidAddressChecks"] for t in traces))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--third", action="store_true", help="run only the third pair of frozen projects")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--packages", type=Path, nargs="+", metavar="DIR")
    mode.add_argument("--parse-only", action="store_true")
    parser.add_argument("--case", action="append")
    args = parser.parse_args()
    hashes, sources = fixtures(args.third)
    if set(args.case or ()) - sources.keys():
        parser.error(f"choose a case from {list(sources)}")
    names = dict.fromkeys(args.case or sources)
    cases, inputs, packages = {}, {}, {}
    for name in names:
        if args.packages:
            candidates = [p / name for p in args.packages if (p / name).is_dir()]
            if len(candidates) != 1:
                parser.error(f"expected exactly one package for {name}, found {candidates}")
            packages[name] = candidates[0]
        data = sources[name][1]
        inputs[name] = parse_histories(*data) if args.third else parse(data)
        _, _, abi, tables = inputs[name]
        actions = [row for table in tables for row in table[1:]]
        failures = sum(row.result == "revert" for row in actions)
        cases[name] = dict(deployments=len(tables), methods=len(abi), success=len(actions) - failures,
                           reverts=failures)
        if args.third:
            cases[name]["pathSteps"] = {method: len(path) for method, path in data[1]["paths"].items()}
    output = dict(fixtures=hashes, cases=cases, parseOnly=args.parse_only)
    if not args.parse_only:
        version, digest, *_ = toolchain.TOOLS["anvil"]
        toolchain.verify(toolchain.BIN / "anvil", digest)
        os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
        output.update(anvil=version, hardfork="Cancun")
        with chain.anvil() as rpc:
            check_gas_schedule(rpc)
            for name, package in packages.items():
                cases[name].update(run_case(rpc, package, inputs[name], sources[name][0]))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
